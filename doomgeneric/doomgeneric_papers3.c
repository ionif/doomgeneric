// doomgeneric platform for the M5Stack PaperS3 panel window (Linux side, GPL-2.0 like doomgeneric).
//
// Video: doomgeneric renders 320x200 palette indices (CMAP256). Each shown frame goes through the
// method that won the comparison in dithering/README.md (row 6): palette -> luma, levels stretched
// so the frame's 2nd-98th percentile spans black..white (smoothed across frames), gamma, a 3x3
// unsharp mask at source resolution, bilinear 3x with the top 60 rows cropped (960x540, the whole
// screen held sideways), Atkinson error diffusion at the panel's full resolution. Sent to
// the core-0 engine in pixel mode: "ESC _ p x" column packets for the columns that changed, then
// ESC]pbsync (the engine shows the newest finished frame once the previous one has settled, about
// 6 frames/s at the default 6 pushes). Pacing (ESC]pbgfxack=1): core 0 reports each frame it starts
// driving (ESC G !, or ESC G . if nothing changed), and Doom converts the next frame so that it
// arrives as that drive ends (DOOM_DRIVE_MS, default 125, minus the measured conversion and send
// time): one frame per drive, from the newest game state, instead of frames waiting in the queue.
// When the reports say the panel takes frames at once (ESC G ., per-pixel drive) every rendered
// frame is converted. Without reports (older firmware) frames are converted every DOOM_FRAME_MS (default 120), and at
// once after a key or pad event.
// Touch controls are drawn over it, see-through: a floating thumb stick at the left, FIRE / USE / WPN
// at the right, ESC / MAP / OK tabs at the top (layout D in ui-mockups/).
//
// Input: stdin (the epd-shell PTY when started from the panel, or the USB console). Core 0 sends
// where the fingers are (ESC]pbtouch=1: ESC G T n, then n x (x y), at most 2) and this file turns
// them into held keys (touches()). Plain keys (USB console) are still accepted; each is held for
// DOOM_HOLD_MS (default 180) and released.
//   arrows move/turn  f fire  space use/open  , . strafe  Enter menu select  Esc menu  Tab map
//   1-7 weapons  y n menu answers; any other printable key goes through as itself.
//
// While a movement button is held (and DOOM_SETTLE_MS, 400, after) frames are dithered with a
// regular 4x4 pattern instead, which is much quicker; standing still gets the sharp error
// diffusion again. DOOM_DITHER=sharp or fast keeps to one.
//
// Environment: DOOM_STICK_DEAD (default 30), DOOM_STICK_RUN (85), DOOM_DETAIL=low, DOOM_SECONDS (quit after that many, for timing), DOOM_GAMMA (default 0.8, after the levels stretch; lower = brighter), DOOM_FRAME_MS,
// DOOM_DRIVE_MS, DOOM_HOLD_MS, DOOM_PROFILE (1: per-stage conversion times at exit). At exit Doom prints frame and timing counts to stderr and /tmp/doom.stats.
// Defaults: without -iwad Doom runs in /home/doom (DOOMWADDIR) and finds the IWAD there; the zone is
// 2048 KiB in all unless -kb or -mb is given (no MMU: -kb takes it in chunks of up to 1 MB; see
// doomgeneric-papers3.patch).
#ifdef PB_SMALL_FB
#include <sys/mman.h>
#endif
#include <errno.h>
#include <fcntl.h>
#include <math.h>
#include <poll.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>

#include "doomgeneric.h"
#include "doomkeys.h"
#include "i_video.h"
#include "m_controls.h"
#ifdef PB_DOOM_STATE   // Doom itself (build-doom.sh): the controls stay hidden on the title screen and its demos
#include "doomstat.h"
#define CONTROLS_SHOWN() (menuactive || (gamestate!=GS_DEMOSCREEN && !demoplayback))
#else
#define CONTROLS_SHOWN() 1
#endif

#define W 960                // the screen held sideways
#define H 540
#define PIC_H 600            // 3x Doom's 200 rows
#define CROP (PIC_H-H)       // rows dropped at the top
#define WORDS (W/32)         // 32 pixels per word, bit i = pixel 32c+i, 1 = black
#define LBYTES (4*WORDS)
#define OW (W/2)             // the buttons are drawn at half resolution
#define OH (H/2)
#define MAXPKT 512
#define HDR 10

static int epd=-1;
static struct termios saved;
static int raw;
// A screen row is one portrait column of the panel with its bits in the same order, so packets need
// no bit transposing.
#ifdef PB_SMALL_FB
// For games loaded into RAM (the microSD card): rows in 4 KB pieces, as 64 KB blocks are scarce there.
static uint32_t *fb[H], *shown[H];
static void no_picture(void){fprintf(stderr,"doom: no memory for the picture\n");exit(1);}
static void alloc_overlay(void);
static void alloc_fb(void) {
    enum { N=34 };                        // rows to a piece
    for(int y=0;y<2*H;++y) {
        uint32_t** r=y<H?&fb[y]:&shown[y-H];
        *r=y%H%N?r[-1]+WORDS:calloc(N,WORDS*sizeof(uint32_t));
        if(!*r)no_picture();
    }
    alloc_overlay();
}
#else
static uint32_t fb[H][WORDS], shown[H][WORDS];
static void alloc_fb(void){}
#endif
// DOOM_GREY=1: 4 levels. A second plane, bit set = grey; with fb (1 = black side) a pixel is black
// (1,0), dark grey (1,1), light grey (0,1) or white (0,0), as the engine's pT/pGT. Allocated only in
// grey mode, each under 64 KB (one page of the board's page pool).
static int grey;
static uint32_t (*gfb)[WORDS], (*gshown)[WORDS];
#ifndef SB_SRC                 // Quake (paperboard/quake) builds this file with -DSB_SRC=152
#define SB_SRC 168          // Doom's status bar: source rows 168-199 (see sb_bits)
#endif
#define SB_OUT (SB_SRC*3)
static uint32_t (*sb_gbits)[WORDS];   // grey plane of the status bar (grey mode)
static unsigned char luma[256];          // palette index -> gray 0..255 (255 = white)
static unsigned char tone[256];          // palette index -> gray after levels + gamma, this frame
static int luma_valid, lv_lo=-1, lv_hi;  // levels, smoothed (x16)
static double gam=0.8;
#define GAMMA_STEPS 1024
static unsigned char gamma_lut[GAMMA_STEPS+1];   // t in 0..1 (x GAMMA_STEPS) -> pow(t,gam)*255
static unsigned frame_ms=120, hold_ms=180, last_frame;
static unsigned settle_ms=400, run_seconds;
static int dither_mode;                  // 0 auto, 1 always sharp, 2 always fast
// The thumb stick (screen pixels; DOOM_STICK_DEAD / DOOM_STICK_RUN try others without rebuilding).
static int stick_dead=30;   // closer to the centre than this: no movement
static int stick_run=85;    // pushed further forward or back than this: run as well (not for turning)
static uint32_t moved_at;                // last time a movement button was down
static int ever_moved;
static struct timespec t_start;
static int prof;                         // DOOM_PROFILE: per-stage conversion times
static int kick;                         // an input event arrived: convert the next frame at once
// Pacing by the panel's reports: paced once one arrives; in_flight = a frame sent and not yet
// reported; ready_at = when the panel should be ready for the next one; lead_ms = conversion +
// send time (smoothed), so conversion starts that long before ready_at.
static int paced, in_flight;
static int free_run;   // the panel takes frames at once (ESC G .: per-pixel drive): convert every frame
static uint32_t ready_at, sent_at, lead_ms=80, drive_ms=125;
// Stats (printed at exit): converted frames, conversion and flush time, bytes sent, and the time
// from an input event to the end of the next frame's flush.
static unsigned st_fast;
static unsigned st_frames, st_kicked, st_events, st_lag_n, st_sb_reused;
static unsigned long long st_conv_us, st_flush_us, st_bytes, st_lag_us, st_lag_max;
static unsigned long long ev_at;         // time of the oldest input event not yet in a sent frame
static unsigned long long now_us(void) {
    struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);
    return (unsigned long long)t.tv_sec*1000000ull+(unsigned long long)t.tv_nsec/1000u;
}
static void print_stats(FILE* f) {
    double secs=(now_us()-((unsigned long long)t_start.tv_sec*1000000ull+(unsigned long long)t_start.tv_nsec/1000u))/1e6;
    unsigned n=st_frames?st_frames:1;
    fprintf(f,"doom: %u frames converted in %.1f s (%.1f/s), %u right after input\n",st_frames,secs,st_frames/secs,st_kicked);
    fprintf(f,"doom: convert %.1f ms, send %.1f ms, %.1f KB per frame (averages); status bar reused in %u\n",
            st_conv_us/1000.0/n,st_flush_us/1000.0/n,st_bytes/1024.0/n,st_sb_reused);
    fprintf(f,"doom: %u of them with the quick dithering\n",st_fast);
    if(st_lag_n)fprintf(f,"doom: input event -> frame sent: %.0f ms average, %.0f ms worst (%u events)\n",
            st_lag_us/1000.0/st_lag_n,st_lag_max/1000.0,st_events);
}


static void put(const void* p,size_t n) {
    while(n){ssize_t r=write(epd,p,n);if(r<0&&errno==EINTR)continue;if(r<=0)return;p=(const char*)p+r;n-=(size_t)r;}
}
static void ctl(const char* s){put(s,strlen(s));}
static void prof_bench(void);
static void restore(void) {
    int was=epd>=0;
    if(epd>=0){if(grey)ctl("\033]pbgrey=0\007");ctl("\033]pbgfx=0\007");close(epd);epd=-1;}
    if(raw){tcsetattr(STDIN_FILENO,TCSANOW,&saved);raw=0;}
    if(was) {
        print_stats(stderr);
        FILE* f=fopen("/tmp/doom.stats","w");
        if(f){print_stats(f);fclose(f);}
        prof_bench();
    }
}
static void on_signal(int s){(void)s;restore();_exit(1);}

void DG_Init(void) {
    const char* e;
    alloc_fb();
    if((e=getenv("DOOM_GAMMA")))gam=atof(e);
    if((e=getenv("DOOM_FRAME_MS")))frame_ms=(unsigned)atoi(e);
    if((e=getenv("DOOM_HOLD_MS")))hold_ms=(unsigned)atoi(e);
    if((e=getenv("DOOM_DRIVE_MS")))drive_ms=(unsigned)atoi(e);
    if((e=getenv("DOOM_PROFILE")))prof=atoi(e)!=0;
    if((e=getenv("DOOM_SETTLE_MS")))settle_ms=(unsigned)atoi(e);
    if((e=getenv("DOOM_SECONDS")))run_seconds=(unsigned)atoi(e);
    if((e=getenv("DOOM_STICK_DEAD")))stick_dead=atoi(e);
    if((e=getenv("DOOM_STICK_RUN")))stick_run=atoi(e);
    if((e=getenv("DOOM_DITHER")))dither_mode=!strcmp(e,"sharp")?1:!strcmp(e,"fast")?2:0;
    if((e=getenv("DOOM_GREY"))&&atoi(e)) {
        gfb=calloc(H,sizeof(*gfb));gshown=calloc(H,sizeof(*gshown));sb_gbits=calloc(PIC_H-SB_OUT,sizeof(*sb_gbits));
        if(gfb&&gshown&&sb_gbits)grey=1;
        else {fprintf(stderr,"doom: no memory for grey, black and white\n");free(gfb);free(gshown);free(sb_gbits);}
    }
    clock_gettime(CLOCK_MONOTONIC,&t_start);
    for(int i=0;i<=GAMMA_STEPS;++i)gamma_lut[i]=(unsigned char)(pow((double)i/GAMMA_STEPS,gam)*255.0+0.5);
    epd=open("/dev/epd",O_WRONLY);
    if(epd<0){perror("doom: /dev/epd");exit(1);}
    if(isatty(STDIN_FILENO)&&!tcgetattr(STDIN_FILENO,&saved)) {
        struct termios t=saved;
        t.c_lflag&=~(ICANON|ECHO|ISIG);t.c_iflag&=~(ICRNL|IXON);t.c_cc[VMIN]=0;t.c_cc[VTIME]=0;
        raw=!tcsetattr(STDIN_FILENO,TCSANOW,&t);
    }
    atexit(restore);
    signal(SIGINT,on_signal);signal(SIGTERM,on_signal);signal(SIGHUP,on_signal);
    ctl("\033]pbgfx=3\007");   // full screen, starts white; shown[] matches
    if(grey)ctl("\033]pbgrey=1\007");   // 4 levels, 1-scan grey push (the engine waits for pixel drive)
    ctl("\033]pbtouch=1\007");   // finger positions (pbgfx=0 at exit restores the keyboard)
    ctl("\033]pbgfxack=1\007");   // frame reports for pacing (ignored by older firmware)
}

static void build_luma(void) {
    for(int i=0;i<256;++i) {
        double y=(0.299*colors[i].r+0.587*colors[i].g+0.114*colors[i].b)/255.0;
        luma[i]=(unsigned char)(y*255.0+0.5);
    }
    luma_valid=1;
}

// Changed rows go out as panel columns: row y is portrait column 539-y. Neighbouring rows share a
// packet while it fits.
static void flush(void) {
    unsigned char pkt[MAXPKT];
    int y=0;
    while(y<H) {
#define SAME(r) (!memcmp(fb[r],shown[r],LBYTES) && (!grey || !memcmp(gfb[r],gshown[r],LBYTES)))
        if(SAME(y)){++y;continue;}
        int lo=LBYTES,hi=-1,y1=y;
        while(y1<H && !SAME(y1)) {
            const unsigned char *f=(const unsigned char*)fb[y1], *o=(const unsigned char*)shown[y1];
            const unsigned char *gf=grey?(const unsigned char*)gfb[y1]:f, *go=grey?(const unsigned char*)gshown[y1]:o;
            int l=0,h=LBYTES-1;
            while(f[l]==o[l] && gf[l]==go[l])++l;
            while(f[h]==o[h] && gf[h]==go[h])--h;
            int nlo=l<lo?l:lo, nhi=h>hi?h:hi;
            if((y1-y+1)*(nhi-nlo+1)*(grey?2:1)>MAXPKT-HDR)break;
            lo=nlo;hi=nhi;++y1;
        }
        int nb=hi-lo+1,nc=y1-y,x0=H-y1;
        pkt[0]=0x1b;pkt[1]='_';pkt[2]='p';pkt[3]=grey?'g':'x';   // 'g': each column's grey bytes follow its own
        pkt[4]=(unsigned char)x0;pkt[5]=(unsigned char)(x0>>8);pkt[6]=(unsigned char)lo;pkt[7]=(unsigned char)nb;
        pkt[8]=(unsigned char)nc;pkt[9]=(unsigned char)(nc>>8);
        unsigned char* p=pkt+HDR;
        for(int r=y1-1;r>=y;--r) {   // ascending columns = descending rows
            memcpy(p,(const unsigned char*)fb[r]+lo,(size_t)nb);p+=nb;
            memcpy(shown[r],fb[r],LBYTES);
            if(grey){memcpy(p,(const unsigned char*)gfb[r]+lo,(size_t)nb);p+=nb;memcpy(gshown[r],gfb[r],LBYTES);}
        }
        put(pkt,(size_t)(p-pkt));
        st_bytes+=(size_t)(p-pkt);
        y=y1;
    }
#undef SAME
    ctl("\033]pbsync\007");
}

#define SW DOOMGENERIC_RESX
#define SH DOOMGENERIC_RESY
// Levels: the frame's 2nd and 98th percentile gray, eased across frames so brightness does not
// pump; then the per-index tone table.
static void build_tone(const uint8_t* src) {
    static unsigned cnt[256], hist[256];
    memset(cnt,0,sizeof(cnt));memset(hist,0,sizeof(hist));
    for(int i=0;i<SW*SH;++i)++cnt[src[i]];
    for(int i=0;i<256;++i)hist[luma[i]]+=cnt[i];
    unsigned acc=0,lo=0,hi=255,n2=SW*SH*2/100,n98=SW*SH*98/100;
    int got_lo=0;
    for(int v=0;v<256;++v){acc+=hist[v];if(!got_lo&&acc>n2){lo=(unsigned)v;got_lo=1;}if(acc>=n98){hi=(unsigned)v;break;}}
    if(hi<lo+16)hi=lo+16;
    if(lv_lo<0){lv_lo=(int)lo*16;lv_hi=(int)hi*16;}
    else{lv_lo+=((int)lo*16-lv_lo)/4;lv_hi+=((int)hi*16-lv_hi)/4;}
    // Integer only: the S3 has no double-precision FPU, and pow() per entry per frame was slow.
    int l=lv_lo, span=lv_hi-lv_lo;   // x16
    if(span<16)span=16;
    for(int i=0;i<256;++i) {
        int t=((luma[i]*16-l)*GAMMA_STEPS)/span;
        tone[i]=gamma_lut[t<0?0:t>GAMMA_STEPS?GAMMA_STEPS:t];
    }
}
// On this chip Linux's memory is PSRAM behind a cache, and every load or store costs several cycles
// even on a hit (profiled: ~4 cycles per access), so the conversion is written to touch memory as
// little as possible: toned rows are cached, neighbours and error terms live in registers.
//
// Toned source rows (tone[] applied), a ring of 4 keyed by row; reset every frame (tone changes).
static uint8_t trows[4][SW];
// Doom's status bar (source rows 168-199 = output rows 504-599) is a separate area: sharpening and
// scaling don't look across its top edge and the dither error doesn't flow into it, so the same status bar always
// dithers the same way. When its source rows and the tone table are unchanged, last frame's bits are
// reused instead of converting it again (and its dots don't change on the panel).
#define SB_BYTES ((SH-SB_SRC)*SW)
static uint8_t sb_tone[256];
#ifdef PB_SMALL_FB
static uint8_t* sb_src;
static uint32_t (*sb_bits)[WORDS];
#else
static uint8_t sb_src[SB_BYTES];
static uint32_t sb_bits[PIC_H-SB_OUT][WORDS];
#endif
static int sb_valid;
static int trow_tag[4];
static const uint8_t* trow(const uint8_t* src,int r) {
    int i=r&3;
    if(trow_tag[i]!=r) {
        const uint8_t* s=src+r*SW;
        uint8_t* d=trows[i];
        for(int x=0;x<SW;++x)d[x]=tone[s[x]];
        trow_tag[i]=r;
    }
    return trows[i];
}
// Source row r after the unsharp mask, 2c - (4c + N + S + E + W)/8 (edges clamped), scaled 3x
// across between pixel centres: out[3i]=s[i-1]+2s[i], out[3i+1]=3s[i], out[3i+2]=2s[i]+s[i+1]
// (values x3).
#define SHARP(x,L,C,R) ({int b_=(4*(C)+u[x]+d[x]+(L)+(R))>>3, v_=2*(C)-b_; v_<0?0:v_>255?255:v_;})
static void hz_row(const uint8_t* src,int r,int16_t* out) {
    int ru=r>0&&r!=SB_SRC?r-1:r, rd=r<SH-1&&r!=SB_SRC-1?r+1:r;   // edges clamped, incl. the status bar's
    const uint8_t *u=trow(src,ru), *m=trow(src,r), *d=trow(src,rd);
    int mL=m[0], mC=m[0], mR=m[1];   // neighbours of x=0 (left edge clamped)
    int s=SHARP(0,mL,mC,mR), prev=s;
    for(int x=0;x<SW;++x) {
        int next=s;                  // right edge clamped
        if(x+1<SW){mL=mC;mC=mR;mR=x+2<SW?m[x+2]:mC;next=SHARP(x+1,mL,mC,mR);}
        out[3*x]=(int16_t)(prev+2*s);out[3*x+1]=(int16_t)(3*s);out[3*x+2]=(int16_t)(2*s+next);
        prev=s;s=next;
    }
}
#undef SHARP
// One output row: value kp*P[x] + kq*Q[x] (the 2 -> 3 step down, x9), Atkinson with the error for
// the next two pixels in registers and each next-row error cell written once.
//   e0: this row's error from earlier rows; e1: next row (adds q from x-1, x, x+1); e2: row after
//   (zero on entry, gets q from x). Same sums as adding q into six cells per pixel.
// Branch-free inner loop (taken branches are expensive on this in-order core): black/white is a
// 0/-1 mask, and e1[-1] is a padding cell so the left edge needs no test. The row's bits collect in
// a register, 32 pixels per word (bit i = pixel 32c+i, 1 = black).
static inline __attribute__((always_inline)) void atk_row(const int16_t* P,int kp,const int16_t* Q,
        int kq,const int16_t* e0,int16_t* e1,int16_t* e2,uint32_t* bits) {
    int r1=0,r2=0,qm1=0,qm2=0;
    for(int c=0;c<WORDS;++c) {
        uint32_t acc=0;
        for(int i=0;i<32;++i) {
            int v=kp*P[i]+(kq?kq*Q[i]:0)+e0[i]+r1;
            int blk=(v-1152)>>31;                 // -1 if black (v < 128 x9), else 0
            int q=v-(~blk&2295);                  // error after black (0) or white (255 x9)
            acc=(acc>>1)|((uint32_t)blk&0x80000000u);
            q=(q+((q>>31)&7))>>3;                 // q/8, rounding toward zero like C division
            r1=r2+q;r2=q;
            e1[i-1]=(int16_t)(e1[i-1]+qm2+qm1+q);   // x=0 writes the padding cell
            qm2=qm1;qm1=q;
            e2[i]=(int16_t)q;
        }
        bits[c]=acc;
        P+=32;Q+=32;e0+=32;e1+=32;e2+=32;
    }
    e1[-1]=(int16_t)(e1[-1]+qm2+qm1);   // e1 now points one past the row: cell W-1
}
// The same to 4 levels (DOOM_GREY=1): black, dark grey, light grey, white at 0, 765, 1530, 2295
// (x9). bits as above (1 = black side: black or dark grey), gbits 1 = one of the greys.
static inline __attribute__((always_inline)) void atk_row4(const int16_t* P,int kp,const int16_t* Q,
        int kq,const int16_t* e0,int16_t* e1,int16_t* e2,uint32_t* bits,uint32_t* gbits) {
    int r1=0,r2=0,qm1=0,qm2=0;
    for(int c=0;c<WORDS;++c) {
        uint32_t acc=0,gacc=0;
        for(int i=0;i<32;++i) {
            int v=kp*P[i]+(kq?kq*Q[i]:0)+e0[i]+r1;
            int lv=(v>=383)+(v>=1148)+(v>=1913);   // 0 black .. 3 white
            int q=v-765*lv;
            acc=(acc>>1)|((uint32_t)(lv<=1)<<31);
            gacc=(gacc>>1)|((uint32_t)(lv==1||lv==2)<<31);
            q=(q+((q>>31)&7))>>3;
            r1=r2+q;r2=q;
            e1[i-1]=(int16_t)(e1[i-1]+qm2+qm1+q);
            qm2=qm1;qm1=q;
            e2[i]=(int16_t)q;
        }
        bits[c]=acc;gbits[c]=gacc;
        P+=32;Q+=32;e0+=32;e1+=32;e2+=32;
    }
    e1[-1]=(int16_t)(e1[-1]+qm2+qm1);
}
// 16 pixels -> 32, each doubled.
static inline uint32_t widen(uint32_t x) {
    x=(x|(x<<8))&0x00FF00FFu;x=(x|(x<<4))&0x0F0F0F0Fu;
    x=(x|(x<<2))&0x33333333u;x=(x|(x<<1))&0x55555555u;
    return x*3;
}
// Controls over the picture (layout D, ui-mockups/): a floating thumb stick at the left, FIRE with
// USE and WPN around it at the right, small ESC / MAP / OK tabs at the top. All see-through: black
// outlines with a white edge so they show on dark and light parts of the picture. Screen pixels of
// the sideways screen; drawn at half resolution. Ids are the old game-pad ids (pb_console.c
// pad_names), so the key table, the "moving" test and the stats stay as they were.
#ifndef PB_LABEL_USE                    // a game may name these two for what its keys do (build-quake.sh)
#define PB_LABEL_USE "USE"
#endif
#ifndef PB_LABEL_MAP
#define PB_LABEL_MAP "MAP"
#endif
enum { ID_UP=0,ID_DOWN=1,ID_LEFT=2,ID_RIGHT=3,ID_FIRE=4,ID_USE=5,ID_RUN=8,ID_ESC=9,ID_ENTER=10,ID_MAP=11,
       ID_YES=12,ID_WPN=13 };
#define STICK_R 100         // the stick's ring; the knob stops at its edge and drags the ring along
#define KNOB_R 30
// Tuning: stick_dead, stick_run (near the top, read in DG_Init).
#define STICK_X0 130        // where the ring rests with no thumb on it
#define STICK_Y0 325
#define TAB_H 64            // touches above this are the tabs
#define SPLIT_X 480         // below the tabs: left of this the stick, right of it the buttons
static const struct { short x,y,r; unsigned char id; const char* label; } rbtn[]={
    {868,352,80,ID_FIRE,"FIRE"},{728,396,44,ID_USE,PB_LABEL_USE},{896,214,42,ID_WPN,"WPN"}};
static const struct { short x,w; unsigned char id; const char* label; } tabs[]={
    {8,86,ID_ESC,"ESC"},{104,86,ID_MAP,PB_LABEL_MAP},{866,86,ID_ENTER,"OK"}};
#define TAB_Y 8
#define TAB_HT 42
static unsigned pad_down;                // held pad ids
static int stick_on, stick_cx=STICK_X0, stick_cy=STICK_Y0, knob_x=STICK_X0, knob_y=STICK_Y0;
static const struct { char c; unsigned char col[5]; } font[]={   // 5x7, bit 0 = top
    {'A',{0x7e,0x11,0x11,0x11,0x7e}},{'C',{0x3e,0x41,0x41,0x41,0x22}},{'E',{0x7f,0x49,0x49,0x49,0x41}},
    {'F',{0x7f,0x09,0x09,0x09,0x01}},{'I',{0x00,0x41,0x7f,0x41,0x00}},{'J',{0x20,0x40,0x41,0x3f,0x01}},
    {'K',{0x7f,0x08,0x14,0x22,0x41}},{'M',{0x7f,0x02,0x0c,0x02,0x7f}},
    {'N',{0x7f,0x04,0x08,0x10,0x7f}},{'O',{0x3e,0x41,0x41,0x41,0x3e}},{'P',{0x7f,0x09,0x09,0x09,0x06}},
    {'R',{0x7f,0x09,0x19,0x29,0x46}},
    {'S',{0x46,0x49,0x49,0x49,0x31}},{'T',{0x01,0x01,0x7f,0x01,0x01}},{'U',{0x3f,0x40,0x40,0x40,0x3f}},
    {'W',{0x3f,0x40,0x38,0x40,0x3f}},{'Y',{0x07,0x08,0x70,0x08,0x07}}};
// The controls at half resolution: ovl = their pixels, ovl_mask = where they cover the picture.
#ifdef PB_SMALL_FB
static uint32_t (*ovl)[OW/32], (*ovl_mask)[OW/32];
// Each under 32 KB, mapped on its own (malloc would gather them into a big block).
static void* piece(size_t n) {
    void* p=mmap(NULL,n,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    if(p==MAP_FAILED)no_picture();
    return p;
}
static void alloc_overlay(void) {
    ovl=piece(OH*sizeof(*ovl));ovl_mask=piece(OH*sizeof(*ovl_mask));
    sb_src=piece(SB_BYTES);sb_bits=piece((PIC_H-SB_OUT)*sizeof(*sb_bits));
}
#else
static uint32_t ovl[OH][OW/32], ovl_mask[OH][OW/32];
#endif
// A pixel of the overlay: black always wins over the white edge, so edges never cut a line.
static void ovl_px(int x,int y,int on) {
    if(x<0||x>=OW||y<0||y>=OH)return;
    uint32_t m=1u<<(x&31);
    if(!on && (ovl_mask[y][x>>5]&m) && (ovl[y][x>>5]&m))return;
    ovl_mask[y][x>>5]|=m;
    if(on)ovl[y][x>>5]|=m;else ovl[y][x>>5]&=~m;
}
// A ring (half-resolution centre and radius): black line w wide, 1-pixel white edge on both sides.
static void ring(int cx,int cy,int r,int w) {
    int ro=r+w/2+1, ri=r-(w+1)/2-1;   // outer and inner edge of the white
    for(int pass=0;pass<2;++pass)
        for(int y=cy-ro;y<=cy+ro;++y)for(int x=cx-ro;x<=cx+ro;++x) {
            int d2=(x-cx)*(x-cx)+(y-cy)*(y-cy);
            if(pass==0 && d2<=ro*ro && d2>=ri*ri)ovl_px(x,y,0);
            if(pass==1 && d2<=(ro-1)*(ro-1) && d2>=(ri+1)*(ri+1))ovl_px(x,y,1);
        }
}
static void rect_line(int x0,int y0,int x1,int y1,int w) {   // outline, w black, white edge
    for(int y=y0-1;y<y1+1;++y)for(int x=x0-1;x<x1+1;++x)
        if(!(x>=x0+w+1&&x<x1-w-1&&y>=y0+w+1&&y<y1-w-1))ovl_px(x,y,0);
    for(int y=y0;y<y1;++y)for(int x=x0;x<x1;++x)
        if(!(x>=x0+w&&x<x1-w&&y>=y0+w&&y<y1-w))ovl_px(x,y,1);
}
// Text centred on (cx,cy), dots sc pixels square, black with a white edge.
static void text(const char* s,int cx,int cy,int sc) {
    int len=(int)strlen(s), tx=cx-((6*len-1)*sc)/2, ty=cy-(7*sc)/2;
    for(int pass=0;pass<2;++pass)
        for(int k=0;k<len;++k)for(unsigned f=0;f<sizeof(font)/sizeof(font[0]);++f) {
            if(font[f].c!=s[k])continue;
            for(int cx_=0;cx_<5;++cx_)for(int cy_=0;cy_<7;++cy_)if(font[f].col[cx_]>>cy_&1) {
                int x=tx+(6*k+cx_)*sc, y=ty+cy_*sc;
                if(pass==0){for(int a=-1;a<=sc;++a)for(int b=-1;b<=sc;++b)ovl_px(x+a,y+b,0);}
                else for(int a=0;a<sc;++a)for(int b=0;b<sc;++b)ovl_px(x+a,y+b,1);
            }
        }
}
static void update_overlay(void) {
    static unsigned drawn=~0u;
    static int dcx=-1,dcy,dkx,dky,dshown=-1;
    int shown=CONTROLS_SHOWN()!=0;
    if(drawn==pad_down && dcx==stick_cx && dcy==stick_cy && dkx==knob_x && dky==knob_y && dshown==shown)return;
    drawn=pad_down;dcx=stick_cx;dcy=stick_cy;dkx=knob_x;dky=knob_y;dshown=shown;
    memset(ovl,0,OH*sizeof(*ovl));memset(ovl_mask,0,OH*sizeof(*ovl_mask));
    if(!shown)return;   // title screen: the whole picture, no controls
    ring(stick_cx/2,stick_cy/2,STICK_R/2,2);
    ring(knob_x/2,knob_y/2,KNOB_R/2,stick_on?4:2);
    for(unsigned i=0;i<sizeof(rbtn)/sizeof(rbtn[0]);++i) {   // a held button gets a thicker ring
        int held=(pad_down>>rbtn[i].id)&1, r=rbtn[i].r/2;
        ring(rbtn[i].x/2,rbtn[i].y/2,r,held?5:2);
        text(rbtn[i].label,rbtn[i].x/2,rbtn[i].y/2,r>=35?3:2);
    }
    for(unsigned i=0;i<sizeof(tabs)/sizeof(tabs[0]);++i) {
        int held=(pad_down>>tabs[i].id)&1 || (tabs[i].id==ID_ENTER && (pad_down>>ID_YES&1));
        rect_line(tabs[i].x/2,TAB_Y/2,(tabs[i].x+tabs[i].w)/2,(TAB_Y+TAB_HT)/2,held?3:1);
        text(tabs[i].label,(tabs[i].x+tabs[i].w/2)/2,(TAB_Y+TAB_HT/2)/2,2);
    }
}
// Screen row y of the picture, with the buttons laid over it, into fb.
static void put_picture_row(const uint32_t* bits,const uint32_t* gbits,int y) {
    const uint32_t *o=ovl[y/2], *m=ovl_mask[y/2];
    memcpy(fb[y],bits,LBYTES);
    if(grey) {   // the buttons are black and white: no grey under them
        memcpy(gfb[y],gbits,LBYTES);
        for(int c=0;c<OW/32;++c)if(m[c]){gfb[y][2*c]&=~widen(m[c]&0xFFFF);gfb[y][2*c+1]&=~widen(m[c]>>16);}
    }
    for(int c=0;c<OW/32;++c) {
        if(!m[c])continue;
        fb[y][2*c]  =(fb[y][2*c]  &~widen(m[c]&0xFFFF))|widen(o[c]&0xFFFF);
        fb[y][2*c+1]=(fb[y][2*c+1]&~widen(m[c]>>16))  |widen(o[c]>>16);
    }
}

// The quick conversion of the view above the status bar, used while moving: a 4x4 ordered (Bayer)
// pattern at full resolution. A table gives, for each palette index, 32 pixels of its pattern, so a
// source pixel (3 output pixels wide) costs one lookup and a mask rather than 3 comparisons.
static uint32_t quick_lut[4][256];   // [output row & 3][palette index]: bit set = black
static uint32_t quick_glut[4][256];  // grey mode: the same for the grey plane
static inline void quick_row(const uint8_t* s,const uint32_t* L,uint32_t* row) {
    for(int g=0;g<WORDS/3;++g,s+=32) {
        row[3*g+0]=(L[s[0]]&0x00000007u)|(L[s[1]]&0x00000038u)|(L[s[2]]&0x000001C0u)|(L[s[3]]&0x00000E00u)
            |(L[s[4]]&0x00007000u)|(L[s[5]]&0x00038000u)|(L[s[6]]&0x001C0000u)|(L[s[7]]&0x00E00000u)
            |(L[s[8]]&0x07000000u)|(L[s[9]]&0x38000000u)|(L[s[10]]&0xC0000000u);
        row[3*g+1]=(L[s[10]]&0x00000001u)|(L[s[11]]&0x0000000Eu)|(L[s[12]]&0x00000070u)|(L[s[13]]&0x00000380u)
            |(L[s[14]]&0x00001C00u)|(L[s[15]]&0x0000E000u)|(L[s[16]]&0x00070000u)|(L[s[17]]&0x00380000u)
            |(L[s[18]]&0x01C00000u)|(L[s[19]]&0x0E000000u)|(L[s[20]]&0x70000000u)|(L[s[21]]&0x80000000u);
        row[3*g+2]=(L[s[21]]&0x00000003u)|(L[s[22]]&0x0000001Cu)|(L[s[23]]&0x000000E0u)|(L[s[24]]&0x00000700u)
            |(L[s[25]]&0x00003800u)|(L[s[26]]&0x0001C000u)|(L[s[27]]&0x000E0000u)|(L[s[28]]&0x00700000u)
            |(L[s[29]]&0x03800000u)|(L[s[30]]&0x1C000000u)|(L[s[31]]&0xE0000000u);
    }
}
static void quick_convert(const uint8_t* src) {
    static const uint8_t bayer[4][4]={{0,8,2,10},{12,4,14,6},{3,11,1,9},{15,7,13,5}};
    uint32_t pat[4][17];   // [row][how many of 16 pixels are white]
    for(int r=0;r<4;++r)
        for(int level=0;level<17;++level) {
            uint32_t m=0;
            for(int x=0;x<4;++x)if(bayer[r][x]>=level)m|=1u<<x;
            pat[r][level]=m*0x11111111u;
        }
    for(int c=0;c<256;++c) {
        if(!grey) {
            int level=(tone[c]*16+127)/255;
            for(int r=0;r<4;++r)quick_lut[r][c]=pat[r][level];
            continue;
        }
        // 4 levels: between level lv and lv+1, the pattern's white cells (not set in pat) go up a level.
        int sv=tone[c]*3, lv=sv/255, level=((sv-lv*255)*16+127)/255;   // lv 0 black .. 3 white
        for(int r=0;r<4;++r) {
            uint32_t up=~pat[r][level];
            quick_lut[r][c] =lv==0?~0u:lv==1?~up:0u;        // black side: black, or dark grey not raised
            quick_glut[r][c]=lv==0?up:lv==1?~0u:lv==2?~up:0u;   // grey: raised black, dark, unraised light
        }
    }
    for(int y=0;y<SB_OUT-CROP;++y) {
        const uint8_t* s=src+((CROP+y)/3)*SW;
        uint32_t row[WORDS],grow[WORDS];
        quick_row(s,quick_lut[y&3],row);
        if(grey)quick_row(s,quick_glut[y&3],grow);
        put_picture_row(row,grow,y);
    }
}
// Profiling (DOOM_PROFILE=1): time per conversion stage, in game and, at exit, for the last frame
// converted 20 more times in a row (warm caches): if that is much faster, Doom's own rendering
// evicts the conversion's data; if not, the code itself is slow on this core.
enum {P_TONE,P_HZ,P_VERT,P_ATK,P_PACK,P_N};
static const char* const prof_names[P_N]={"tone table","sharpen+scale across","(in Atkinson)","scale down+Atkinson","buttons+store"};
static unsigned long long prof_us[P_N], prof_last, prof_cpu_us, prof_frames;
#define PROF_START() do{if(prof)prof_last=now_us();}while(0)
#define PROF(i) do{if(prof){unsigned long long t_=now_us();prof_us[i]+=t_-prof_last;prof_last=t_;}}while(0)
static unsigned long long cpu_us(void) {
    struct timespec t;clock_gettime(CLOCK_PROCESS_CPUTIME_ID,&t);
    return (unsigned long long)t.tv_sec*1000000ull+(unsigned long long)t.tv_nsec/1000u;
}
static void convert(void) {
    unsigned long long c0=prof?cpu_us():0;
    if(palette_changed||!luma_valid){build_luma();palette_changed=false;}
    const uint8_t* src=(const uint8_t*)DG_ScreenBuffer;
    PROF_START();
    build_tone(src);
    PROF(P_TONE);
    // The 3x bilinear step has a fixed pattern: each source pixel gives 3 output pixels with weights
    // (1,2) (3,0) (2,1) over the pixel before, itself and the one after, in both directions. Each
    // sharpened source row is scaled across once (hz_row, x3); output rows mix two of those (x3
    // again, inside atk_row), so values are 0..2295 (x9) and the Atkinson threshold and error work
    // in the same units - no division per pixel. The cropped rows aren't converted at all.
    static int16_t hz[3][W];          // source row r is in hz[r%3]
    int hz_tag[3]={-1,-1,-1};
    static int16_t err_buf[3][W+1];   // [0] of each row: padding for e1[-1]
    static uint32_t bits[WORDS];      // bits of the current output row
    static uint32_t gbits[WORDS];     // and its grey plane (grey mode)
    update_overlay();
    memset(err_buf,0,sizeof(err_buf));
    for(int i=0;i<4;++i)trow_tag[i]=-1;
    int moving=(pad_down&0xCF)!=0 || (ever_moved && DG_GetTicksMs()-moved_at<settle_ms);   // arrows, strafe
    int fast=dither_mode==2 || (dither_mode==0 && moving);
    // The status bar is always converted the sharp way (its numbers are unreadable otherwise). While
    // moving it is redone only when its picture changes, not for the small tone changes each frame.
    int sb_same=sb_valid && !memcmp(src+SB_SRC*SW,sb_src,SB_BYTES) && (fast || !memcmp(tone,sb_tone,sizeof(sb_tone)));
    if(sb_same)++st_sb_reused;
    if(fast){++st_fast;quick_convert(src);}
    for(int oy=fast?SB_OUT:CROP;oy<PIC_H;++oy) {
        int j=oy/3, ph=oy%3;
        if(oy>=SB_OUT && sb_same) {   // status bar unchanged: last frame's bits
            put_picture_row(sb_bits[oy-SB_OUT],grey?sb_gbits[oy-SB_OUT]:NULL,oy-CROP);
            continue;
        }
        if(oy==SB_OUT){memset(err_buf[oy%3],0,sizeof(err_buf[0]));memset(err_buf[(oy+1)%3],0,sizeof(err_buf[0]));}
        // The two source rows this output row mixes, clamped to the picture or the status bar.
        int first=j>=SB_SRC?SB_SRC:0, last=j>=SB_SRC?SH-1:SB_SRC-1;
        int a=j, b=j, ka=3, kb=0;
        if(ph==0){a=j>first?j-1:j;ka=1;b=j;kb=2;}
        else if(ph==2){ka=2;b=j<last?j+1:j;kb=1;}
        if(hz_tag[a%3]!=a){hz_row(src,a,hz[a%3]);hz_tag[a%3]=a;}
        if(hz_tag[b%3]!=b){hz_row(src,b,hz[b%3]);hz_tag[b%3]=b;}
        PROF(P_HZ);
        int16_t *e0=err_buf[oy%3]+1,*e1=err_buf[(oy+1)%3]+1,*e2=err_buf[(oy+2)%3]+1;
        if(grey)atk_row4(hz[a%3],ka,hz[b%3],kb,e0,e1,e2,bits,gbits);
        else atk_row(hz[a%3],ka,hz[b%3],kb,e0,e1,e2,bits);
        memset(e0-1,0,sizeof(err_buf[0]));   // becomes the row two ahead
        if(oy>=SB_OUT){memcpy(sb_bits[oy-SB_OUT],bits,sizeof(sb_bits[0]));if(grey)memcpy(sb_gbits[oy-SB_OUT],gbits,sizeof(sb_bits[0]));}
        PROF(P_ATK);
        put_picture_row(bits,gbits,oy-CROP);
        PROF(P_PACK);
    }
    if(!sb_same){memcpy(sb_src,src+SB_SRC*SW,SB_BYTES);memcpy(sb_tone,tone,sizeof(sb_tone));sb_valid=1;}
    if(prof){prof_cpu_us+=cpu_us()-c0;++prof_frames;}
}
static void print_prof(FILE* f,const char* what) {
    if(!prof_frames)return;
    unsigned long long all=0;
    for(int i=0;i<P_N;++i)all+=prof_us[i];
    fprintf(f,"doom: %s, %llu frames: %.1f ms per frame (%.1f ms CPU time)\n",what,prof_frames,
            all/1000.0/prof_frames,prof_cpu_us/1000.0/prof_frames);
    for(int i=0;i<P_N;++i)fprintf(f,"doom:   %-22s %5.1f ms\n",prof_names[i],prof_us[i]/1000.0/prof_frames);
}
static void prof_bench(void) {   // at exit: the last frame again, 20 times in a row
    if(!prof||!prof_frames||!luma_valid)return;
    static unsigned long long game_us[P_N],game_cpu,game_frames;
    memcpy(game_us,prof_us,sizeof(prof_us));game_cpu=prof_cpu_us;game_frames=prof_frames;
    memset(prof_us,0,sizeof(prof_us));prof_cpu_us=0;prof_frames=0;
    for(int i=0;i<20;++i)convert();
    static unsigned long long b_us[P_N],b_cpu,b_frames;
    memcpy(b_us,prof_us,sizeof(prof_us));b_cpu=prof_cpu_us;b_frames=prof_frames;
    FILE* outs[2]={stderr,fopen("/tmp/doom.stats","a")};
    for(int o=0;o<2;++o) {
        if(!outs[o])continue;
        memcpy(prof_us,game_us,sizeof(prof_us));prof_cpu_us=game_cpu;prof_frames=game_frames;
        print_prof(outs[o],"conversion in game");
        memcpy(prof_us,b_us,sizeof(prof_us));prof_cpu_us=b_cpu;prof_frames=b_frames;
        print_prof(outs[o],"same frame again, 20 times in a row");
    }
    if(outs[1])fclose(outs[1]);
}

static void read_input(void);
void DG_DrawFrame(void) {
    read_input();   // pick up the panel's latest report
    uint32_t now=DG_GetTicksMs();
    if(run_seconds && now>run_seconds*1000)exit(0);
    if(free_run) {
        // Per-pixel drive takes every frame at once: no waiting for reports. A report that says the
        // panel is busy again (row mode, ESC G !) switches pacing back on.
    } else if(paced) {
        if(in_flight && now-sent_at<500)return;                 // not reported yet (500 ms: lost)
        if(luma_valid && (int32_t)(now+lead_ms-ready_at)<0)return;   // too early: it would wait
    } else if(luma_valid && now-last_frame<frame_ms && !palette_changed && !kick)return;
    last_frame=now;
    if(kick)++st_kicked;
    kick=0;
    unsigned long long ev=ev_at, t0=now_us();
    ev_at=0;
    convert();
    unsigned long long t1=now_us();
    flush();
    unsigned long long t2=now_us();
    ++st_frames;st_conv_us+=t1-t0;st_flush_us+=t2-t1;
    in_flight=1;sent_at=DG_GetTicksMs();
    lead_ms=(lead_ms*3+(unsigned)((t2-t0)/1000))/4;
    if(ev){unsigned long long l=t2-ev;st_lag_us+=l;++st_lag_n;if(l>st_lag_max)st_lag_max=l;}
}

void DG_SleepMs(uint32_t ms){usleep(ms*1000u);}
uint32_t DG_GetTicksMs(void) {
    struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);
    return (uint32_t)((t.tv_sec-t_start.tv_sec)*1000+(t.tv_nsec-t_start.tv_nsec)/1000000);
}

// ---- keys: presses from stdin, each released hold_ms later ----
#define MAXHELD 8
static struct { unsigned char key; uint32_t until; } held[MAXHELD];
static unsigned char queue[32][2];          // pressed, key
static unsigned qr,qw;
static void push(int pressed,unsigned char key) {
    if(qw-qr<32){queue[qw%32][0]=(unsigned char)pressed;queue[qw%32][1]=key;++qw;}
    kick=1;++st_events;if(!ev_at)ev_at=now_us();
}
static void press(unsigned char key) {
    uint32_t until=DG_GetTicksMs()+hold_ms;
    for(int i=0;i<MAXHELD;++i)if(held[i].key==key){held[i].until=until;return;}   // still down: extend
    for(int i=0;i<MAXHELD;++i)if(!held[i].key){held[i].key=key;held[i].until=until;push(1,key);return;}
    push(1,key);push(0,key);
}
static unsigned char map_char(unsigned char c) {
    switch(c) {
    case 'f': case 'F': return KEY_FIRE;
    case ' ': return KEY_USE;
    case ',': return KEY_STRAFE_L;
    case '.': return KEY_STRAFE_R;
    case '\r': case '\n': return KEY_ENTER;
    case '\t': return KEY_TAB;
    case 0x7f: case 8: return KEY_BACKSPACE;
    default: return (c>='A'&&c<='Z')?(unsigned char)(c-'A'+'a'):c;
    }
}
// Game-pad button ids (pb_console.c pad_names) -> Doom keys.
static const unsigned char pad_keys[14]={KEY_UPARROW,KEY_DOWNARROW,KEY_LEFTARROW,KEY_RIGHTARROW,KEY_FIRE,
    KEY_USE,KEY_STRAFE_L,KEY_STRAFE_R,KEY_RSHIFT,KEY_ESCAPE,KEY_ENTER,KEY_TAB,'y',']'};
static void set_pad(int id,int down) {
    if(((pad_down>>id)&1)==(unsigned)down)return;
    if((1u<<id)&0xCF){moved_at=DG_GetTicksMs();ever_moved=1;}   // press or release of a movement key
    if(down)pad_down|=1u<<id;else pad_down&=~(1u<<id);
    if(id==ID_WPN)key_nextweapon=']';   // vanilla leaves next-weapon unbound; bind it on first use
    push(down,pad_keys[id]);
}
static void pad_event(unsigned char c) {   // the firmware's own pad (ESC]pbpad=1), if a program asks for it
    int down=c>='a'&&c<'a'+14, id=down?c-'a':c-'A';
    if(id>=0&&id<14)set_pad(id,down);
}
// ---- touch (ESC]pbtouch=1): where the fingers are, at most 2, turned into the controls above ----
// OK answers a yes/no question with 'y' and is Enter otherwise. The game says whether a question is
// up: PB_OK_YES_VAR names its global for that (Doom messageToPrint, Heretic askforquit); with
// PB_OK_BOTH (Quake, whose menus ignore 'y') OK sends both; otherwise it is Enter alone (Wolfenstein
// answers its questions with FIRE).
#ifdef PB_OK_YES_VAR
extern int PB_OK_YES_VAR;
#define OK_YES() (PB_OK_YES_VAR!=0)
#else
#define OK_YES() 0
#endif
enum { F_NONE,F_STICK,F_BTN,F_TAB };
static struct { int x,y,role; unsigned mask; } fing[2];
static int nfing;
static int nearest_button(int x,int y) {   // the right-hand button the touch is nearest, by radius
    int best=0;long bd=-1;
    for(unsigned i=0;i<sizeof(rbtn)/sizeof(rbtn[0]);++i) {
        long dx=x-rbtn[i].x,dy=y-rbtn[i].y, d=(dx*dx+dy*dy)*10000/((long)rbtn[i].r*rbtn[i].r);
        if(bd<0||d<bd){bd=d;best=(int)i;}
    }
    return rbtn[best].id;
}
static unsigned tab_mask(int x) {
    for(unsigned i=0;i<sizeof(tabs)/sizeof(tabs[0]);++i)
        if(x>=tabs[i].x-12 && x<tabs[i].x+tabs[i].w+12) {
            if(tabs[i].id!=ID_ENTER)return 1u<<tabs[i].id;
#ifdef PB_OK_BOTH
            return 1u<<ID_YES|1u<<ID_ENTER;
#else
            return OK_YES()?1u<<ID_YES:1u<<ID_ENTER;
#endif
        }
    return 0;
}
static unsigned stick_keys(int x,int y) {
    int dx=x-stick_cx, dy=y-stick_cy;
    long d2=(long)dx*dx+(long)dy*dy;
    if(d2>(long)STICK_R*STICK_R) {   // past the ring: drag the ring along so reversing is quick
        double d=sqrt((double)d2), k=STICK_R/d;
        stick_cx=x-(int)lrint(dx*k);stick_cy=y-(int)lrint(dy*k);
        dx=x-stick_cx;dy=y-stick_cy;d2=(long)dx*dx+(long)dy*dy;
    }
    knob_x=x;knob_y=y;
    if(d2<(long)stick_dead*stick_dead)return 0;
    // 8 directions: a key is on when its axis is within 60 degrees of the push (sin 30 = 0.5), so
    // only pushes 30-60 degrees off straight are diagonals; mostly-forward stays forward.
    double d=sqrt((double)d2), t=0.5*d;
    unsigned m=0;
    if(dy<-t)m|=1u<<ID_UP;
    if(dy>t)m|=1u<<ID_DOWN;
    if(dx<-t)m|=1u<<ID_LEFT;
    if(dx>t)m|=1u<<ID_RIGHT;
    if(dy<-stick_run||dy>stick_run)m|=1u<<ID_RUN;
    return m;
}
static void touches(int n,const int* px,const int* py) {
    int x[2],y[2],from[2]={-1,-1};
    for(int i=0;i<n;++i){x[i]=py[i];y[i]=539-px[i];}   // portrait panel -> the sideways screen
    // Which old finger each new touch is: the nearest (both ways round tried for two).
    #define D2(i,j) ((long)(x[i]-fing[j].x)*(x[i]-fing[j].x)+(long)(y[i]-fing[j].y)*(y[i]-fing[j].y))
    const long near=250L*250;
    if(n==2&&nfing==2){
        if(D2(0,0)+D2(1,1)<=D2(0,1)+D2(1,0)){from[0]=0;from[1]=1;}else{from[0]=1;from[1]=0;}
        for(int i=0;i<2;++i)if(D2(i,from[i])>near)from[i]=-1;
    } else if(nfing==1) {
        int best=-1;long bd=near;
        for(int i=0;i<n;++i)if(D2(i,0)<=bd){bd=D2(i,0);best=i;}
        if(best>=0)from[best]=0;
    } else if(nfing==2&&n==1) from[0]=D2(0,0)<=D2(0,1)?(D2(0,0)<=near?0:-1):(D2(0,1)<=near?1:-1);
    #undef D2
    int had_stick=0;
    for(int i=0;i<n;++i)if(from[i]>=0&&fing[from[i]].role==F_STICK)had_stick=1;
    typeof(fing) nf={{0}};
    unsigned m=0;
    int stick=0;
    for(int i=0;i<n;++i) {
        nf[i].x=x[i];nf[i].y=y[i];
        if(from[i]>=0){nf[i].role=fing[from[i]].role;nf[i].mask=fing[from[i]].mask;}
        else if(!CONTROLS_SHOWN()){nf[i].role=F_TAB;nf[i].mask=1u<<ID_ESC;}   // no controls: any tap opens the menu
        else if(y[i]<TAB_H){nf[i].role=F_TAB;nf[i].mask=tab_mask(x[i]);}
        else if(x[i]<SPLIT_X && !had_stick){nf[i].role=F_STICK;nf[i].mask=0;had_stick=1;
            stick_cx=x[i];stick_cy=y[i];}   // the stick starts where the thumb lands
        else if(x[i]<SPLIT_X){nf[i].role=F_NONE;nf[i].mask=0;}   // a second thumb on the stick side
        else {nf[i].role=F_BTN;nf[i].mask=0;}
        if(nf[i].role==F_BTN && y[i]>=TAB_H && x[i]>=SPLIT_X-80)nf[i].mask=1u<<nearest_button(x[i],y[i]);
        if(nf[i].role==F_STICK){nf[i].mask=stick_keys(x[i],y[i]);stick=1;}
        m|=nf[i].mask;
    }
    memcpy(fing,nf,sizeof(fing));nfing=n;
    stick_on=stick;
    if(!stick){stick_cx=knob_x=STICK_X0;stick_cy=knob_y=STICK_Y0;}
    for(int id=0;id<14;++id)if(((pad_down^m)>>id)&1 && !(m>>id&1))set_pad(id,0);   // releases first
    for(int id=0;id<14;++id)if(((pad_down^m)>>id)&1)set_pad(id,1);
}
static int two(const unsigned char* p){return ((p[0]-'0')<<6)|(p[1]-'0');}
static void read_input(void) {
    static unsigned char buf[256];
    static int len;
    static uint32_t partial_at;   // when an unfinished escape sequence was left in buf
    ssize_t r;
    while(len<(int)sizeof(buf) && (r=read(STDIN_FILENO,buf+len,sizeof(buf)-(size_t)len))>0){len+=(int)r;partial_at=DG_GetTicksMs();}
    int i=0;
    while(i<len) {
        unsigned char c=buf[i];
        if(c!=0x1b) {
            if(c==3){restore();exit(0);}   // Ctrl-C (ISIG is off)
            press(map_char(c));++i;continue;
        }
        int have=len-i;
        if(have>=2 && buf[i+1]!='G' && buf[i+1]!='[' && buf[i+1]!='O'){press(KEY_ESCAPE);++i;continue;}
        if(have<3)break;
        if(buf[i+1]=='G') {
            unsigned char g=buf[i+2];
            if(g=='T') {   // ESC G T n, then n x (x y), two characters each
                if(have<4)break;
                int n=buf[i+3]-'0';
                if(n<0||n>2){i+=4;continue;}
                if(have<4+4*n)break;
                int tx[2],ty[2];
                for(int f=0;f<n;++f){tx[f]=two(buf+i+4+4*f);ty[f]=two(buf+i+6+4*f);}
                touches(n,tx,ty);
                i+=4+4*n;continue;
            }
            if(g=='!'||g=='.') {   // the panel started driving our frame (or had nothing to do)
                paced=1;in_flight=0;free_run=g=='.';
                ready_at=DG_GetTicksMs()+(g=='!'?drive_ms:0);
            } else pad_event(g);
            i+=3;continue;
        }
        unsigned char k=0;
        switch(buf[i+2]){case 'A':k=KEY_UPARROW;break;case 'B':k=KEY_DOWNARROW;break;
                         case 'C':k=KEY_RIGHTARROW;break;case 'D':k=KEY_LEFTARROW;break;}
        if(k){press(k);i+=3;}else{press(KEY_ESCAPE);++i;}
    }
    if(i>0){memmove(buf,buf+i,(size_t)(len-i));len-=i;}
    // A lone Esc key (USB console) never gets the rest of a sequence: 60 ms with nothing more read
    // and it is just Esc.
    if(len && buf[0]==0x1b && len<3 && DG_GetTicksMs()-partial_at>60){press(KEY_ESCAPE);memmove(buf,buf+1,(size_t)--len);}
    if(len==sizeof(buf))len=0;   // garbage: start again
}
int DG_GetKey(int* pressed,unsigned char* key) {
    read_input();
    uint32_t now=DG_GetTicksMs();
    for(int i=0;i<MAXHELD;++i)if(held[i].key && (int32_t)(now-held[i].until)>=0){push(0,held[i].key);held[i].key=0;}
    if(qr==qw)return 0;
    *pressed=queue[qr%32][0];*key=queue[qr%32][1];++qr;
    return 1;
}
void DG_SetWindowTitle(const char* title){(void)title;}

int main(int argc,char** argv) {
    // Non-blocking reads: VMIN=0 covers a tty. Only set O_NONBLOCK on a pipe or file - on a tty it
    // is shared with the shell, which would inherit it after Doom exits.
    if(!isatty(STDIN_FILENO))fcntl(STDIN_FILENO,F_SETFL,fcntl(STDIN_FILENO,F_GETFL)|O_NONBLOCK);
    setenv("DOOMWADDIR","/home/doom",0);
    // Page cache (e.g. a recently read WAD) holds RAM the zone needs: drop it (root only; harmless
    // otherwise). The zone is taken in chunks, but bigger free blocks mean fewer of them.
    sync();
    int dc=open("/proc/sys/vm/drop_caches",O_WRONLY);
    if(dc>=0){if(write(dc,"3\n",2)<0){}close(dc);}
    int has_zone=0,has_iwad=0;
    for(int i=1;i<argc;++i) {
        if(!strcmp(argv[i],"-kb")||!strcmp(argv[i],"-mb"))has_zone=1;
        if(!strcmp(argv[i],"-iwad"))has_iwad=1;
    }
    // doomgeneric only searches the current directory for an IWAD (DOOMWADDIR is compiled out), so
    // without -iwad run from DOOMWADDIR; its config and saves land there too.
    if(!has_iwad) {
        const char* dir=getenv("DOOMWADDIR");
        if(dir && chdir(dir)!=0)fprintf(stderr,"doom: cannot enter %s\n",dir);
    }
    static char* args[64];
    int n=0;
    for(int i=0;i<argc&&n<60;++i)args[n++]=argv[i];
    if(!has_zone){args[n++]="-kb";args[n++]="2048";}
    args[n]=NULL;
    doomgeneric_Create(n,args);
    // DOOM_DETAIL=low: Doom's low-detail renderer (half as many columns). Not saved in its config.
    const char* detail=getenv("DOOM_DETAIL");
    if(detail && !strcmp(detail,"low")) {
        extern int screenblocks;
        void R_SetViewSize(int blocks,int detail);
        R_SetViewSize(screenblocks,1);
    }
    for(;;)doomgeneric_Tick();
}
