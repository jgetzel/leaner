#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
typedef struct ck_win ck_win;
typedef struct { float x, y; } ck_vec2;
typedef struct { int32_t x, y; } ck_ivec2;
typedef struct { uint8_t bytes[296]; } ck_config;
typedef enum { CK_A, CK_B } ck_mode;
typedef void (*ck_cb)(void* user, int n);
ck_win* ck_open(const char* title, int w, int h, uint64_t flags);
void ck_close(ck_win* w);
bool ck_ready(ck_win* w);
ck_vec2 ck_scale(ck_vec2 v, float k);
int ck_set_mode(ck_win* w, ck_mode m);
void ck_fill(const float* xs, size_t n);
void ck_size(ck_win* w, int* wd, int* ht);
void ck_watch(ck_win* w, ck_cb f, void* user);
size_t ck_handle(void);
int64_t ck_ticks(void);
uint32_t ck_flags(void);
int ck_status(void);
ck_config ck_config_init(uint32_t kind);
ck_ivec2 ck_ipos(ck_win* w);
int ck_log(const char* fmt, ...);
