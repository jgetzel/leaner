#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <fcntl.h>
#include <unistd.h>
#include <lean/lean.h>
extern void __real_lean_dec_ref_cold(lean_object *);
extern void __real_mi_free(void *);
extern void *__real_lean_alloc_object(size_t);
extern void *__real_lean_alloc_small_object_core(unsigned);
extern lean_object *__real_lean_io_mono_nanos_now(void);
static unsigned long allocs, cur, mx, big, calls, total;
#define MAXF 100000
static struct { unsigned long ns, allocs, frees, cmax, cns, rss; } fr[MAXF];
static unsigned long clocks, f0_ns, f0_allocs, f0_frees, f_cmax, f_cns;
static unsigned long rss_kb(void) {
  static int fd = -2; char b[64]; unsigned long sz, res;
  if (fd == -2) fd = open("/proc/self/statm", O_RDONLY);
  ssize_t n = fd < 0 ? -1 : pread(fd, b, sizeof b - 1, 0);
  if (n <= 0) return 0;
  b[n] = 0; return sscanf(b, "%lu %lu", &sz, &res) == 2 ? res * (sysconf(_SC_PAGESIZE) / 1024) : 0;
}
static unsigned long now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1000000000ul + t.tv_nsec; }
void *__wrap_lean_alloc_object(size_t sz) { allocs++; return __real_lean_alloc_object(sz); }
void *__wrap_lean_alloc_small_object_core(unsigned sz) { allocs++; return __real_lean_alloc_small_object_core(sz); }
void __wrap_mi_free(void *p) { cur++; total++; __real_mi_free(p); }
void __wrap_lean_dec_ref_cold(lean_object *o) {
  int timed = !lean_is_scalar(o) && (lean_ptr_tag(o) == LeanArray || (lean_ptr_tag(o) <= LeanMaxCtorTag && lean_ctor_num_objs(o) > 0 && o->m_cs_sz >= 32));
  unsigned long t = timed ? now() : 0, before = total;
  __real_lean_dec_ref_cold(o);
  if (timed) f_cns += now() - t;
  cur = total - before;
  calls++; if (cur > mx) mx = cur; if (cur > f_cmax) f_cmax = cur; if (cur >= 1000) big++;
}
lean_object *__wrap_lean_io_mono_nanos_now(void) {
  clocks++;
  if (clocks >= 2 && clocks % 2 == 1) {
    unsigned long f = (clocks - 3) / 2;
    if (f < MAXF) { fr[f].ns = now() - f0_ns; fr[f].allocs = allocs - f0_allocs; fr[f].frees = total - f0_frees; fr[f].cmax = f_cmax; fr[f].cns = f_cns; fr[f].rss = rss_kb(); }
  }
  lean_object *r = __real_lean_io_mono_nanos_now();
  if (clocks >= 2 && clocks % 2 == 0) { f0_allocs = allocs; f0_frees = total; f_cmax = 0; f_cns = 0; f0_ns = now(); }
  return r;
}
__attribute__((destructor)) static void report(void) {
  fprintf(stderr, "game allocs total %lu\ngame cascade max_objects %lu\ngame cascade cascades_ge_1000 %lu\ngame cascade top_level_frees %lu\ngame cascade objects_freed %lu\n", allocs, mx, big, calls, total);
  unsigned long n = clocks >= 3 ? (clocks - 2) / 2 : 0; if (n > MAXF) n = MAXF;
  for (unsigned long f = 0; f < n; f++)
    fprintf(stderr, "game frame f=%lu ns=%lu allocs=%lu frees=%lu cascade_max=%lu cascade_ns=%lu rss_kb=%lu\n", f, fr[f].ns, fr[f].allocs, fr[f].frees, fr[f].cmax, fr[f].cns, fr[f].rss);
}
