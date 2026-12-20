#include <pthread.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

void* mi_malloc(size_t n);
void mi_free(void* p);
size_t mi_usable_size(const void* p);
void mi_thread_done(void);
size_t hpl_rt_live_blocks(void);

#define N 6000
#define ROUNDS 60
#define K 500
static void* a[N]; static void* b[N]; static void* r[2][K];
static int failed;
static pthread_barrier_t bar;

static size_t size_of(unsigned i) {
  static const size_t s[] = { 8, 16, 24, 40, 64, 104, 256, 1024, 1032, 4096, 9000, 16384, 20000, 70000 };
  return s[i % (sizeof s / sizeof s[0])];
}
static void* get(unsigned i, unsigned tag) {
  size_t n = size_of(i);
  unsigned char* p = mi_malloc(n);
  if (p == NULL || ((uintptr_t)p & 7) != 0 || mi_usable_size(p) < n) { failed = 1; return NULL; }
  memset(p, (unsigned char)(i * 7 + tag), n);
  return p;
}
static void put(void* q, unsigned i, unsigned tag, int code) {
  size_t n = size_of(i);
  unsigned char* p = q, c = (unsigned char)(i * 7 + tag);
  if (p == NULL) return;
  for (size_t k = 0; k < n; k++) if (p[k] != c) { failed = code; break; }
  mi_free(p);
}

static void* first(void* arg) {
  (void)arg;
  for (unsigned i = 0; i < N; i++) a[i] = get(i, 1);
  for (unsigned i = 0; i < N; i++) put(b[i], i, 2, 2);
  mi_thread_done();
  return NULL;
}
static void* second(void* arg) {
  (void)arg;
  for (unsigned i = 0; i < N; i++) a[i] = get(i, 3);
  for (unsigned i = 0; i < N; i++) put(a[i], i, 3, 4);
  mi_thread_done();
  return NULL;
}
static void* pair(void* arg) {
  unsigned me = (unsigned)(uintptr_t)arg;
  for (unsigned round = 0; round < ROUNDS; round++) {
    for (unsigned i = 0; i < K; i++) r[me][i] = get(i + round, 5 + me);
    pthread_barrier_wait(&bar);
    for (unsigned i = 0; i < K; i++) put(r[1 - me][i], i + round, 5 + (1 - me), 5);
    pthread_barrier_wait(&bar);
  }
  mi_thread_done();
  return NULL;
}

uint32_t alloc_threads_test(uint32_t x) {
  (void)x;
  pthread_t t, u;
  size_t before = hpl_rt_live_blocks();
  for (unsigned i = 0; i < N; i++) b[i] = get(i, 2);
  if (pthread_create(&t, NULL, first, NULL) != 0) return 100;
  pthread_join(t, NULL);
  for (unsigned i = 0; i < N; i++) put(a[i], i, 1, 3);
  if (pthread_create(&t, NULL, second, NULL) != 0) return 100;
  pthread_join(t, NULL);
  pthread_barrier_init(&bar, NULL, 2);
  if (pthread_create(&t, NULL, pair, (void*)0) != 0 || pthread_create(&u, NULL, pair, (void*)1) != 0) return 100;
  pthread_join(t, NULL); pthread_join(u, NULL);
  if (failed) return (uint32_t)failed;
  return hpl_rt_live_blocks() == before ? 0 : 6;
}
