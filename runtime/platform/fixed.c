#define _GNU_SOURCE
#include <errno.h>
#include <stdlib.h>
#include <time.h>
#include <unistd.h>
#include <sys/mman.h>

#ifndef HPL_FIXED_ARENA_BYTES
#define HPL_FIXED_ARENA_BYTES ((size_t)1 << 30)
#endif

static int hpl_plat_fixed_argc;
static char** hpl_plat_fixed_argv;

int main(int argc, char** argv) {
  hpl_plat_fixed_argc = argc;
  hpl_plat_fixed_argv = argv;
  return hpl_start();
}

static const hpl_plat_err hpl_plat_fixed_ok = { HPL_PLAT_OK, 0, NULL };
static hpl_plat_err hpl_plat_fixed_err(int e) { hpl_plat_err r = { HPL_PLAT_OTHER, e, NULL }; return r; }

void hpl_plat_exit(int code) { exit(code); }
void hpl_plat_abort(void) { abort(); }

hpl_plat_err hpl_plat_write(int stream, const void* p, size_t n) {
  const char* q = (const char*)p;
  while (n > 0) {
    ssize_t r = write(stream, q, n);
    if (r < 0) { if (errno == EINTR) continue; return hpl_plat_fixed_err(errno); }
    q += r; n -= (size_t)r;
  }
  return hpl_plat_fixed_ok;
}

hpl_plat_err hpl_plat_read(int stream, void* p, size_t n, size_t* got) {
  for (;;) {
    ssize_t r = read(stream, p, n);
    if (r >= 0) { *got = (size_t)r; return hpl_plat_fixed_ok; }
    if (errno != EINTR) { *got = 0; return hpl_plat_fixed_err(errno); }
  }
}

int hpl_plat_is_terminal(int stream) { (void)stream; return 0; }
size_t hpl_plat_buffer_size(int stream) { (void)stream; return 0; }

char** hpl_plat_args(int* argc) { *argc = hpl_plat_fixed_argc; return hpl_plat_fixed_argv; }

void* hpl_plat_arena(size_t* size) {
  static void* block;
  if (block == NULL) {
    void* p = mmap(NULL, HPL_FIXED_ARENA_BYTES, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (p == MAP_FAILED) abort();
    block = p;
  }
  *size = HPL_FIXED_ARENA_BYTES;
  return block;
}

uint64_t hpl_plat_clock_mono_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000u + (uint64_t)ts.tv_nsec;
}
hpl_plat_err hpl_plat_clock_wall(int64_t* sec, uint32_t* nsec) {
  struct timespec ts;
  if (clock_gettime(CLOCK_REALTIME, &ts) != 0) return hpl_plat_fixed_err(errno);
  *sec = ts.tv_sec; *nsec = (uint32_t)ts.tv_nsec;
  return hpl_plat_fixed_ok;
}
void hpl_plat_sleep_ns(uint64_t ns) {
  struct timespec ts = { (time_t)(ns / 1000000000u), (long)(ns % 1000000000u) };
  while (nanosleep(&ts, &ts) != 0 && errno == EINTR) {}
}
