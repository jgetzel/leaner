#define HPL_FFI_IMPL
#include <lean/lean.h>
#include "game2.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

extern __thread struct { uint64_t heartbeat; void* theap; } lean_g_tls;
lean_object* INIT_FN(uint8_t builtin);
void lean_initialize_runtime_module(void);
void lean_io_mark_end_initialization(void);

static uint64_t now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (uint64_t)t.tv_sec * 1000000000ull + t.tv_nsec; }
static int cmp(const void* a, const void* b) { uint64_t x = *(const uint64_t*)a, y = *(const uint64_t*)b; return x < y ? -1 : x > y; }
static uint64_t pct(uint64_t* v, size_t n, size_t num, size_t den) { qsort(v, n, sizeof *v, cmp); return v[(n * num + den - 1) / den - 1]; }
static uint64_t fnv(uint64_t h, uint64_t v) { return (h ^ v) * 1099511628211ull; }
static uint32_t bits(float f) { uint32_t b; memcpy(&b, &f, 4); return b; }

static uint64_t render(uint64_t h, const struct Entity* es, size_t n) {
  for (size_t i = 0; i < n; i++) {
    h = fnv(h, bits(es[i].x)); h = fnv(h, bits(es[i].y)); h = fnv(h, bits(es[i].vx)); h = fnv(h, bits(es[i].vy));
    h = fnv(h, es[i].hp); h = fnv(h, es[i].kind);
  }
  return h;
}

int main(int argc, char** argv) {
  const char* lang = argc > 1 ? argv[1] : "lean";
  int json = 0, k = 0; size_t nums[2] = {20000, 3000};
  for (int i = 2; i < argc; i++) { if (!strcmp(argv[i], "--json")) json = 1; else if (k < 2) nums[k++] = strtoul(argv[i], 0, 10); }
  size_t n = nums[0], frames = nums[1];
  lean_initialize_runtime_module();
  lean_object* r = INIT_FN(1);
  if (lean_io_result_is_error(r)) { fprintf(stderr, "game2: Lean initialization failed\n"); return 1; }
  lean_dec_ref(r);
  lean_io_mark_end_initialization();
  struct Entity* es = calloc(n, sizeof *es), *scratch = malloc(n * sizeof *es);
  hpl_cb_update_cb* cb = update_cb_new((struct St){ 88172645463325252ull, 0 }, n);
  uint64_t *ft = malloc(frames * 8), *bt = malloc(frames * 8), *rt = malloc(frames * 8), *al = malloc(frames * 8);
  uint64_t h = 14695981039346656037ull, total0 = now(); int err = 0;
  for (size_t f = 0; f < frames; f++) {
    uint64_t a0 = lean_g_tls.heartbeat, t0 = now();
    err |= update_cb(cb, 1.0f / 60.0f, es, n);
    uint64_t t1 = now();
    al[f] = lean_g_tls.heartbeat - a0; ft[f] = t1 - t0;
    h = render(h, es, n);
    rt[f] = now() - t1;
    uint64_t b0 = now(); memcpy(scratch, es, n * sizeof *es); __asm__ volatile("" ::: "memory"); memcpy(es, scratch, n * sizeof *es); bt[f] = now() - b0;
  }
  uint64_t total = now() - total0, sum_al = 0, sum_ft = 0;
  for (size_t f = 0; f < frames; f++) sum_al += al[f];
  for (size_t f = 0; f < frames; f++) sum_ft += ft[f];
  h = fnv(fnv(h, cb->state.rng), cb->state.frame);
  uint64_t a_p50 = pct(al, frames, 50, 100), a_max = al[frames - 1];
  uint64_t f50 = pct(ft, frames, 50, 100), f90 = pct(ft, frames, 90, 100), f99 = pct(ft, frames, 99, 100), fmax = ft[frames - 1];
  uint64_t b50 = pct(bt, frames, 50, 100), r50 = pct(rt, frames, 50, 100);
  if (json)
    printf("{\"bench\":\"game2\",\"lang\":\"%s\",\"n\":%zu,\"frames\":%zu,\"checksum\":%llu,\"err\":%d,\"total_ns\":%llu,\"update_p50_ns\":%llu,\"update_p90_ns\":%llu,\"update_p99_ns\":%llu,\"update_max_ns\":%llu,\"memcpy_p50_ns\":%llu,\"render_p50_ns\":%llu,\"allocs_per_frame_mean\":%llu,\"allocs_per_frame_p50\":%llu,\"allocs_per_frame_max\":%llu}\n",
      lang, n, frames, (unsigned long long)h, err, (unsigned long long)total, (unsigned long long)f50, (unsigned long long)f90, (unsigned long long)f99, (unsigned long long)fmax,
      (unsigned long long)b50, (unsigned long long)r50, (unsigned long long)(sum_al / frames), (unsigned long long)a_p50, (unsigned long long)a_max);
  else {
    printf("game2 %s config n=%zu frames=%zu\n", lang, n, frames);
    printf("game2 %s checksum %llu\n", lang, (unsigned long long)h);
    printf("game2 %s err %d\n", lang, err);
    printf("game2 %s total_ns %llu\n", lang, (unsigned long long)total);
    printf("game2 %s update_p50_ns %llu\ngame2 %s update_p90_ns %llu\ngame2 %s update_p99_ns %llu\ngame2 %s update_max_ns %llu\n", lang, (unsigned long long)f50, lang, (unsigned long long)f90, lang, (unsigned long long)f99, lang, (unsigned long long)fmax);
    printf("game2 %s boundary_memcpy_p50_ns %llu\ngame2 %s render_p50_ns %llu\n", lang, (unsigned long long)b50, lang, (unsigned long long)r50);
    printf("game2 %s allocs_per_frame mean=%llu p50=%llu max=%llu\n", lang, (unsigned long long)(sum_al / frames), (unsigned long long)a_p50, (unsigned long long)a_max);
  }
  update_cb_free(cb);
  return 0;
}
