# doomgeneric on the M5Stack PaperS3

This branch runs Doom on the M5Stack PaperS3 (ESP32-S3 with a 960x540 e-paper touch panel) under
Linux.

- `doomgeneric/doomgeneric_papers3.c` is the platform file. It draws to the panel through `/dev/epd`
  in black and white, or in 4 greys with `DOOM_GREY=1`. For touch it has a floating thumb stick on
  the left and FIRE / USE / weapon buttons on the right. The controls are drawn as a see-through
  overlay and hidden on the title screen.
- Small changes to `doomgeneric.c` and `i_system.c` for the board.
- `SLOWTURNTICS` is 0, because touch turning needs no slow start.

Build it with `-DPB_OK_YES_VAR=messageToPrint -DPB_DOOM_STATE` (the OK button answers Doom's yes/no
questions, and the controls know when a game is on screen). Env: `DOOM_STICK_DEAD`,
`DOOM_STICK_RUN` (thumb stick dead zone and run distance, in pixels).
