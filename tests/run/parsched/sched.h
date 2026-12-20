#include <pthread.h>
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

enum { HS_LOAD, HS_STORE, HS_CAS, HS_CALL, HS_PARK, HS_WOKE, HS_UNPARK, HS_MORE, HS_START, HS_EXIT, HS_BODY };
#define HS_MAXSTEPS 300000
#define HS_MAXT 64
typedef struct { uint32_t thr; uint8_t op, ok; size_t a, x, y; } hs_step_t;
typedef struct {
  char why[1024];
  uint32_t nsteps, nthr, limit, stays, stick, early, drops[2];
  uint64_t hash;
  char out[512];
  hs_step_t steps[HS_MAXSTEPS];
} hs_shared_t;
static hs_shared_t* hs_sh;

enum { HS_FREE, HS_RUN, HS_PARKED };
typedef struct { int st; size_t pa, pv, job; uint32_t num; pthread_cond_t cv; } hs_thr_t;
static hs_thr_t hs_t[HS_MAXT];
static pthread_mutex_t hs_mu = PTHREAD_MUTEX_INITIALIZER;
static int hs_cur, hs_on;
static __thread int hs_me;
static uint64_t hs_rng;
static int hs_limit, hs_stays, hs_stick, hs_early;

static long ds_dead_at(size_t a);
static uint64_t ds_sym(size_t a);
static void ds_name(char* b, size_t n, size_t a);
static void ds_fail(const char* fmt, ...);

static uint64_t hs_next(void) {
  uint64_t z = (hs_rng += 0x9e3779b97f4a7c15ull);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull; z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
  return z ^ (z >> 31);
}

static void hs_log(int op, size_t a, size_t x, size_t y, int ok) {
  uint32_t n = hs_sh->nsteps;
  if (n >= HS_MAXSTEPS) ds_fail("step-limit: %u steps without the run ending (a livelock?)", n);
  hs_sh->steps[n] = (hs_step_t){hs_t[hs_me].num, (uint8_t)op, (uint8_t)ok, a, x, y};
  hs_sh->nsteps = n + 1;
  uint64_t h = hs_sh->hash;
  uint64_t w[4] = {((uint64_t)hs_t[hs_me].num << 8) | (uint64_t)op | ((uint64_t)ok << 7), ds_sym(a), ds_sym(x), ds_sym(y)};
  for (int i = 0; i < 4; i++) { h ^= w[i]; h *= 0x100000001b3ull; h ^= h >> 29; }
  hs_sh->hash = h;
}

static void hs_parked(char* b, size_t n) {
  size_t k = 0; b[0] = 0;
  for (int i = 0; i < HS_MAXT && k + 64 < n; i++)
    if (hs_t[i].st == HS_PARKED) { char a[48]; ds_name(a, sizeof a, hs_t[i].pa); k += (size_t)snprintf(b + k, n - k, " t%u on %s while %zu;", hs_t[i].num, a, hs_t[i].pv); }
}

static void hs_handoff(void) {
  int c[HS_MAXT], n = 0;
  for (int i = 0; i < HS_MAXT; i++) if (hs_t[i].st == HS_RUN) c[n++] = i;
  if (n == 0) { char b[768]; hs_parked(b, sizeof b); ds_fail("deadlock: no thread can run; parked:%s", b); }
  int nx = (hs_t[hs_me].st == HS_RUN && (int)(hs_next() % 1000) < hs_stick) ? hs_me : c[hs_next() % (uint64_t)n];
  if (nx == hs_me) return;
  hs_cur = nx;
  pthread_cond_signal(&hs_t[nx].cv);
  if (hs_t[hs_me].st == HS_FREE) return;
  while (hs_cur != hs_me) pthread_cond_wait(&hs_t[hs_me].cv, &hs_mu);
}

static void hs_step(int op, size_t a) {
  if (!hs_on) return;
  pthread_mutex_lock(&hs_mu);
  hs_handoff();
  pthread_mutex_unlock(&hs_mu);
  long d = ds_dead_at(a);
  if (d >= 0) {
    static const char* const nm[] = {"load", "store", "cas", "call", "park", "woke", "unpark", "more", "start", "exit", "body"};
    hs_log(op, a, 0, 0, 0);
    char w[48]; ds_name(w, sizeof w, a);
    ds_fail("touched-after-join: t%u %s of %s (record %ld) after its join returned (or after its release)", hs_t[hs_me].num, nm[op], w, d);
  }
}

static inline size_t hs_raw_load(size_t a) { hs_step(HS_LOAD, a); size_t v = __atomic_load_n((size_t*)a, __ATOMIC_SEQ_CST); if (hs_on) hs_log(HS_LOAD, a, v, 0, 1); return v; }
static inline uint8_t hs_raw_store(size_t a, size_t v) { hs_step(HS_STORE, a); __atomic_store_n((size_t*)a, v, __ATOMIC_SEQ_CST); if (hs_on) hs_log(HS_STORE, a, v, 0, 1); return 0; }
static inline uint8_t hs_raw_cas(size_t a, size_t e, size_t n) {
  hs_step(HS_CAS, a);
  size_t o = e;
  uint8_t ok = __atomic_compare_exchange_n((size_t*)a, &o, n, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
  if (hs_on) hs_log(HS_CAS, a, e, ok ? n : o, ok);
  return ok;
}
static inline uint8_t hs_raw_call(size_t f, size_t x) { hs_step(HS_CALL, x); if (hs_on) hs_log(HS_CALL, x, 0, 0, 1); ((void (*)(size_t))f)(x); return 0; }
#define hpl_raw_load hs_raw_load
#define hpl_raw_store hs_raw_store
#define hpl_raw_cas hs_raw_cas
#define hpl_raw_call hs_raw_call

static void hs_body(size_t j) { hs_step(HS_BODY, j); hs_log(HS_BODY, j, 0, 0, 1); }

static size_t hpl_thr_limit(void) { return (size_t)hs_limit; }
static uint8_t hpl_thr_stays(void) { return (uint8_t)hs_stays; }

static uint8_t hpl_thr_park(size_t a, size_t v) {
  hs_step(HS_PARK, a);
  pthread_mutex_lock(&hs_mu);
  size_t w = __atomic_load_n((size_t*)a, __ATOMIC_SEQ_CST);
  if (w != v || (hs_early && hs_next() % 4 == 0)) { hs_log(HS_PARK, a, v, w, 0); pthread_mutex_unlock(&hs_mu); return 0; }
  hs_log(HS_PARK, a, v, w, 1);
  hs_t[hs_me].st = HS_PARKED; hs_t[hs_me].pa = a; hs_t[hs_me].pv = v;
  hs_handoff();
  hs_log(HS_WOKE, a, v, 0, 1);
  pthread_mutex_unlock(&hs_mu);
  return 0;
}

static uint8_t hpl_thr_unpark(size_t a) {
  pthread_mutex_lock(&hs_mu);
  hs_handoff();
  size_t n = 0;
  for (int i = 0; i < HS_MAXT; i++) if (hs_t[i].st == HS_PARKED && hs_t[i].pa == a) { hs_t[i].st = HS_RUN; n++; }
  hs_log(HS_UNPARK, a, n, 0, 1);
  pthread_mutex_unlock(&hs_mu);
  return 0;
}

static void* hs_thread(void* p) {
  int me = (int)(intptr_t)p;
  pthread_mutex_lock(&hs_mu);
  hs_me = me;
  while (hs_cur != me) pthread_cond_wait(&hs_t[me].cv, &hs_mu);
  size_t job = hs_t[me].job;
  hs_log(HS_START, job, 0, 0, 1);
  pthread_mutex_unlock(&hs_mu);
  if (job) hpl_thr_run_job(job); else hpl_thr_run_work();
  pthread_mutex_lock(&hs_mu);
  hs_log(HS_EXIT, job, 0, 0, 1);
  hs_t[me].st = HS_FREE;
  hs_handoff();
  pthread_mutex_unlock(&hs_mu);
  return 0;
}

static uint8_t hpl_thr_more(size_t job) {
  pthread_mutex_lock(&hs_mu);
  hs_handoff();
  int s = -1;
  for (int i = 0; i < HS_MAXT; i++) if (hs_t[i].st == HS_FREE) { s = i; break; }
  if (s < 0) ds_fail("backend: more than %d threads at once", HS_MAXT);
  hs_t[s].st = HS_RUN; hs_t[s].job = job; hs_t[s].num = hs_sh->nthr++;
  hs_log(HS_MORE, job, hs_t[s].num, 0, 1);
  pthread_mutex_unlock(&hs_mu);
  pthread_t th; pthread_attr_t at;
  pthread_attr_init(&at); pthread_attr_setdetachstate(&at, PTHREAD_CREATE_DETACHED); pthread_attr_setstacksize(&at, 1 << 20);
  if (pthread_create(&th, &at, hs_thread, (void*)(intptr_t)s)) ds_fail("backend: pthread_create failed");
  pthread_attr_destroy(&at);
  return 0;
}

static void hs_init(uint64_t seed) {
  hs_rng = seed * 0x2545f4914f6cdd1dull + 1;
  for (int i = 0; i < 8; i++) (void)hs_next();
  hs_limit = 1 + (int)(hs_next() % 4);
  hs_stays = (int)(hs_next() % 2);
  static const int sticks[] = {0, 500, 900, 990};
  hs_stick = sticks[hs_next() % 4];
  hs_early = hs_next() % 4 == 0;
  for (int i = 0; i < HS_MAXT; i++) { hs_t[i].st = HS_FREE; pthread_cond_init(&hs_t[i].cv, 0); }
  hs_t[0].st = HS_RUN; hs_t[0].num = 0; hs_sh->nthr = 1;
  hs_me = 0; hs_cur = 0; hs_on = 1;
  hs_sh->limit = (uint32_t)hs_limit; hs_sh->stays = (uint32_t)hs_stays; hs_sh->stick = (uint32_t)hs_stick; hs_sh->early = (uint32_t)hs_early;
}

static int hs_quiesce(size_t wake) {
  for (;;) {
    pthread_mutex_lock(&hs_mu);
    int run = 0, onwake = 0, bad = 0;
    for (int i = 0; i < HS_MAXT; i++) {
      if (i == hs_me) continue;
      if (hs_t[i].st == HS_RUN) run++;
      if (hs_t[i].st == HS_PARKED) { if (hs_stays && hs_t[i].pa == wake) onwake++; else bad++; }
    }
    if (!run) {
      if (bad) { char b[768]; hs_parked(b, sizeof b); ds_fail("lost-wakeup: the run ended with threads parked for good:%s", b); }
      pthread_mutex_unlock(&hs_mu);
      return onwake;
    }
    hs_handoff();
    pthread_mutex_unlock(&hs_mu);
  }
}

static size_t hs_workers(void) {
  size_t n = 0;
  for (int i = 0; i < HS_MAXT; i++) if (i != hs_me && hs_t[i].st != HS_FREE && hs_t[i].job == 0) n++;
  return n;
}
