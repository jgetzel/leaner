#define HPL_FFI_IMPL
#include "ffi.h"

_Static_assert(sizeof(Vtx) == 20 && offsetof(Vtx, x) == 0 && offsetof(Vtx, u) == 12 && offsetof(Vtx, v) == 16, "Vtx");
_Static_assert(sizeof(Mixed) == 48 && offsetof(Mixed, w) == 8 && offsetof(Mixed, d) == 16 && offsetof(Mixed, on) == 18
               && offsetof(Mixed, id) == 20 && offsetof(Mixed, pos) == 24, "Mixed");

void vtx_scale(Vtx* xs, size_t n, float k) {
  for (size_t i = 0; i < n; i++) { xs[i].x *= k; xs[i].y *= k; xs[i].z *= k; }
}

float vtx_sum(const Vtx* xs, size_t n) {
  float s = 0;
  for (size_t i = 0; i < n; i++) s += xs[i].x + xs[i].y + xs[i].z + xs[i].u + xs[i].v;
  return s;
}

float vtx_max(const Vtx* xs, size_t n) {
  float m = 0;
  for (size_t i = 0; i < n; i++) if (xs[i].x > m) m = xs[i].x;
  return m;
}

size_t vtx_addr(const Vtx* xs, size_t n) { (void)n; return (size_t)xs; }

void mixed_bump(Mixed* xs, size_t n, int16_t by) {
  for (size_t i = 0; i < n; i++) {
    xs[i].tag++; xs[i].d += by; xs[i].on = !xs[i].on; xs[i].id += 1000; xs[i].pos.x += 0.5f; xs[i].w *= 2;
  }
}

Mixed mixed_mk(Vtx p, uint8_t tag, int16_t d, double w) {
  Mixed m = { .tag = tag, .w = w, .d = d, .on = tag & 1, .id = (uint32_t)tag * 7, .pos = p };
  return m;
}

void f64_axpy(double a, const double* xs, size_t xs_len, double* ys, size_t ys_len) {
  for (size_t i = 0; i < xs_len && i < ys_len; i++) ys[i] += a * xs[i];
}

void bytes_xor(uint8_t* bs, size_t len, uint8_t k) { for (size_t i = 0; i < len; i++) bs[i] ^= k; }
double f64s_sum(const double* xs, size_t len) { double s = 0; for (size_t i = 0; i < len; i++) s += xs[i]; return s; }
static uint32_t counter;
uint32_t ffi_tick(void) { return ++counter; }
void ffi_note(uint16_t x) { counter += x; }
uint32_t ffi_peek(uint16_t x) { return counter + x; }

#include <stdlib.h>
#include <string.h>
uint32_t str_len(const char* s) { return (uint32_t)strlen(s); }
uint32_t str_sum(const char* s, size_t n) { uint32_t t = s[n] == 0 ? 1000 : 0; for (size_t i = 0; i < n; i++) t += (uint8_t)s[i]; return t; }
Vtx vtx_load(float seed) { counter++; Vtx v = { seed, seed + 1, seed + 2, seed + 3, (float)counter }; return v; }
Vtx vtx_peek(float seed) { Vtx v = { seed, seed * 2, seed * 3, seed * 4, 0 }; return v; }
void bytes_tick(uint8_t* bs, size_t n) { for (size_t i = 0; i < n; i++) bs[i] += (uint8_t)counter; }
float ref_sum(const void* v, uint32_t n) { float t = 0; for (uint32_t i = 0; i < n; i++) t += ((const float*)v)[i]; return t; }
int32_t ref_i(const void* v) { return *(const int16_t*)v * 2; }
float nolen_sum(const void* xs, size_t n) { return vtx_sum(xs, n); }
void nolen_fill(void* bs, size_t n, uint8_t k) { memset(bs, k, n); }
uint8_t out_div(uint32_t a, uint32_t b, void* q) { if (!b) return 0; *(uint32_t*)q = a / b; return 1; }
void out_vtx(void* v, float k) { ((Vtx*)v)->x *= k; ((Vtx*)v)->v += k; }
uint32_t out_two(int16_t x, void* lo, void* hi) { *(int8_t*)lo = (int8_t)(*(int8_t*)lo + x * 2); *(double*)hi *= x; return (uint32_t)(x * x); }
Buf buf_new(uint32_t n) { uint32_t* p = malloc(n * sizeof *p); for (uint32_t i = 0; i < n; i++) p[i] = i * i; Buf b = { (size_t)p, n }; return b; }
uint32_t buf_get(size_t p, uint32_t i) { return ((uint32_t*)p)[i]; }
void buf_free(Buf b) { free((void*)b.p); }

uint32_t ffi_layout_errors(uint8_t seed) {
  size_t got[] = { sizeof(Vtx), offsetof(Vtx, y), offsetof(Vtx, z), offsetof(Vtx, u), offsetof(Vtx, v), _Alignof(Vtx),
                   sizeof(Mixed), offsetof(Mixed, w), offsetof(Mixed, d), offsetof(Mixed, on), offsetof(Mixed, id),
                   offsetof(Mixed, pos), _Alignof(Mixed) };
  size_t want[] = { 20, 4, 8, 12, 16, 4, 48, 8, 16, 18, 20, 24, 8 };
  uint32_t e = seed;
  for (size_t i = 0; i < sizeof(got) / sizeof(got[0]); i++) e += got[i] != want[i];
  return e;
}
