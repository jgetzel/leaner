#define HPL_FFI_IMPL
#include "callback.h"
#include <pthread.h>
#include <sched.h>
#include <string.h>

extern __thread struct { uint64_t heartbeat; void* theap; } lean_g_tls;

void lean_initialize_thread(void);
void lean_finalize_thread(void);

struct job { hpl_cb_audio_cb* cb; uint64_t iters; size_t n; float buf[256]; int err; uint64_t allocs; };
static uint64_t g_allocs;

static void* audio_thread(void* p) {
  struct job* j = (struct job*)p;
  uint64_t h0 = lean_g_tls.heartbeat;
  for (uint64_t k = 0; k < j->iters; k++) j->err |= audio_cb(j->cb, 0.5f, j->buf, j->n);
  j->allocs = lean_g_tls.heartbeat - h0;
  return 0;
}

static uint64_t mixbits(uint64_t h, uint32_t b) { return (h ^ b) * 0x100000001B3ull; }
static uint32_t fbits(float f) { uint32_t b; memcpy(&b, &f, 4); return b; }

uint64_t run_audio(uint64_t iters, size_t n) {
  static struct job j;
  if (n > 256) return 0;
  j.cb = audio_cb_new((struct Osc){ 0.0f, 0.001f }, n); j.iters = iters; j.n = n; j.err = 0;
  memset(j.buf, 0, sizeof j.buf);
  pthread_t t;
  if (pthread_create(&t, 0, audio_thread, &j) != 0 || pthread_join(t, 0) != 0) return 0;
  uint64_t h = 0xcbf29ce484222325ull;
  for (size_t k = 0; k < n; k++) h = mixbits(h, fbits(j.buf[k]));
  h = mixbits(h, fbits(j.cb->state.phase));
  float big[300];
  int over = audio_cb(j.cb, 1.0f, big, 300);
  h = mixbits(h, (uint32_t)(j.err * 16 + over));
  audio_cb_free(j.cb);
  g_allocs = j.allocs;
  return h;
}

uint64_t run_allocs(void) { return g_allocs; }

uint32_t run_mix(void) { return fbits(mix_cb(1.0f, 3.0f, 0.25f)); }

struct gjob { hpl_cb_grow_cb* cb; float buf[4]; int rc; };
static void* grow_thread(void* p) {
  struct gjob* g = (struct gjob*)p;
  lean_initialize_thread();
  for (int k = 0; k < 3; k++) g->rc = g->rc * 4 + grow_cb(g->cb, g->buf, 4);
  lean_finalize_thread();
  return 0;
}

uint64_t run_grow(void) {
  static struct gjob g;
  g.cb = grow_cb_new(7, 8);
  for (int k = 0; k < 4; k++) g.buf[k] = (float)k;
  pthread_t t;
  if (pthread_create(&t, 0, grow_thread, &g) != 0 || pthread_join(t, 0) != 0) return 0;
  uint64_t h = g.cb->state * 1000u + (uint64_t)g.rc;
  for (int k = 0; k < 4; k++) h = mixbits(h, fbits(g.buf[k]));
  grow_cb_free(g.cb);
  return h;
}

uint64_t run_decay(void) {
  hpl_cb_decay_cb* cb = decay_cb_new(0, 8);
  struct Osc buf[8];
  for (int k = 0; k < 8; k++) buf[k] = (struct Osc){ (float)k, 0.5f };
  int rc = decay_cb(cb, 3, buf, 4);
  rc = rc * 4 + decay_cb(cb, 2, buf, 6);
  rc = rc * 4 + decay_cb(cb, 1, buf, 9);
  uint64_t h = cb->state * 1000000u + (uint64_t)rc * 1000u + (uint64_t)(buf[0].phase * 4.0f);
  decay_cb_free(cb);
  return h;
}

struct pjob { hpl_cb_synth_cb* cb; uint32_t want; double total; float last; uint64_t allocs; int phase1; };
static uint64_t g_port_allocs;
static void* synth_thread(void* p) {
  struct pjob* j = (struct pjob*)p;
  float buf[8];
  uint64_t h0 = lean_g_tls.heartbeat;
  while (j->cb->state < j->want) {
    synth_cb(j->cb, buf, 8);
    j->total += (double)buf[0] - 1.0;
  }
  __atomic_store_n(&j->phase1, 1, __ATOMIC_RELEASE);
  while (j->cb->state < j->want + 1) synth_cb(j->cb, buf, 8);
  synth_cb(j->cb, buf, 8);
  j->last = buf[0];
  j->allocs = lean_g_tls.heartbeat - h0;
  return 0;
}

uint64_t run_ports(uint32_t n) {
  static struct pjob j;
  j.cb = synth_cb_new(0, 8); j.want = n; j.total = 0; j.phase1 = 0;
  synth_cb_set_gain(j.cb, 1.0f);
  pthread_t t;
  if (pthread_create(&t, 0, synth_thread, &j) != 0) return 0;
  double sent = 0;
  for (uint32_t k = 0; k < n; k++) {
    struct Note e = { (float)(k % 7), k % 3 + 1 };
    while (!synth_cb_push_notes(j.cb, e)) sched_yield();
    sent += (double)e.pitch * e.len;
  }
  while (!__atomic_load_n(&j.phase1, __ATOMIC_ACQUIRE)) sched_yield();
  synth_cb_set_gain(j.cb, 2.0f);
  while (!synth_cb_push_notes(j.cb, (struct Note){ 0.0f, 1 })) sched_yield();
  if (pthread_join(t, 0) != 0) return 0;
  uint64_t h = (uint64_t)j.cb->state * 1000u + (j.total == sent) * 100u + (uint64_t)(j.last * 10.0f);
  synth_cb_free(j.cb);
  g_port_allocs = j.allocs;
  return h;
}

uint64_t run_port_allocs(void) { return g_port_allocs; }

static uint64_t g_lib_allocs;
struct rjob { void (*cb)(void*, unsigned int); uint64_t iters; float buf[160]; uint64_t allocs; };
static void* ray_thread(void* p) {
  struct rjob* j = (struct rjob*)p;
  uint64_t h0 = lean_g_tls.heartbeat;
  for (uint64_t k = 0; k < j->iters; k++) j->cb(j->buf, 64);
  j->allocs = lean_g_tls.heartbeat - h0;
  return 0;
}

uint64_t run_ray(void (*cb)(void*, unsigned int), uint64_t iters) {
  static struct rjob j;
  j.cb = cb; j.iters = iters;
  for (int k = 0; k < 160; k++) j.buf[k] = 1.0f;
  pthread_t t;
  if (pthread_create(&t, 0, ray_thread, &j) != 0 || pthread_join(t, 0) != 0) return 0;
  g_lib_allocs = j.allocs;
  uint64_t h = 0xcbf29ce484222325ull;
  for (int k = 0; k < 128; k++) h = mixbits(h, fbits(j.buf[k]));
  for (int k = 0; k < 160; k++) j.buf[k] = 1.0f;
  cb(j.buf, 65);
  int zeros = 0;
  for (int k = 0; k < 130; k++) zeros += j.buf[k] == 0.0f;
  h = mixbits(h, (uint32_t)zeros * 1000u + (j.buf[130] == 1.0f));
  hpl_cb_ray_cb* c = hpl_cbs_ray_cb;
  if (c) h = mixbits(h, fbits(c->state.phase));
  return h;
}

uint64_t lib_allocs(void) { return g_lib_allocs; }

uint64_t run_ma(void (*cb)(void*, float*, const void*, uint32_t)) {
  float out[16];
  for (int r = 0; r < 20; r++) cb((void*)0x1, out, 0, 16);
  uint64_t h = 0xcbf29ce484222325ull;
  for (int k = 0; k < 16; k++) h = mixbits(h, fbits(out[k]));
  return mixbits(h, fbits(hpl_cbs_ma_cb->state.phase));
}

struct ljob { void (*cb)(void*, unsigned int); float a, b; };
static void* lsynth_thread(void* p) {
  struct ljob* j = (struct ljob*)p;
  float buf[8];
  j->cb(buf, 8); j->a = buf[0];
  j->cb(buf, 8); j->b = buf[0];
  return 0;
}
uint64_t run_lsynth(void (*cb)(void*, unsigned int)) {
  static struct ljob j;
  j.cb = cb;
  pthread_t t;
  if (pthread_create(&t, 0, lsynth_thread, &j) != 0 || pthread_join(t, 0) != 0) return 0;
  return (uint64_t)j.a * 1000u + (uint64_t)j.b;
}
