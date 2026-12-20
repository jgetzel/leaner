#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static inline void hpl_fork(size_t j);
static inline void hpl_join(size_t j);
static inline void hpl_detach(size_t j, uint8_t dedicated);
static inline size_t hpl_drop(size_t j);
static inline size_t hpl_par_pool(void);
static void hpl_thr_run_work(void);
static void hpl_thr_run_job(size_t j);

#define DS_W 12
#define DS_MAXJOBS 128
enum { W_RUN, W_STATE, W_PREV, W_NEXT, W_KIND, W_IN, W_OUT, W_C0, W_C1, W_ORDER, W_RAN };
enum { K_LEAF, K_SLOW, K_PARENT };
static size_t ds_mem[DS_MAXJOBS * DS_W] __attribute__((aligned(64)));
static uint32_t ds_n;
static uint32_t ds_runs[DS_MAXJOBS], ds_ended[DS_MAXJOBS], ds_dead[DS_MAXJOBS], ds_rel[DS_MAXJOBS];
static size_t ds_want[DS_MAXJOBS];
#ifdef HPL_TASK_RT
#define DS_CW 16
#define DS_MAXCELLS 128
static size_t ds_cmem[DS_MAXCELLS * DS_CW] __attribute__((aligned(64)));
static uint32_t ds_cn, ds_clive, ds_cdead[DS_MAXCELLS];
static inline int ds_is_cell(size_t a) { size_t b = (size_t)ds_cmem; return a >= b && a < b + sizeof ds_cmem; }
static inline size_t ds_cid(size_t a) { return (a - (size_t)ds_cmem) / (DS_CW * 8); }
#endif
#define LD(x) __atomic_load_n(&(x), __ATOMIC_SEQ_CST)
#define ST(x, v) __atomic_store_n(&(x), (v), __ATOMIC_SEQ_CST)
#define INC(x) __atomic_add_fetch(&(x), 1, __ATOMIC_SEQ_CST)

static void ds_leaf(size_t j);
static void ds_parent(size_t j);
static long ds_dead_at(size_t a) {
  size_t b = (size_t)ds_mem;
#ifdef HPL_TASK_RT
  if (ds_is_cell(a)) return LD(ds_cdead[ds_cid(a)]) ? (long)(DS_MAXJOBS + ds_cid(a)) : -1;
#endif
  if (a < b || a >= b + sizeof ds_mem) return -1;
  size_t id = (a - b) / (DS_W * 8);
  return LD(ds_dead[id]) ? (long)id : -1;
}
static uint64_t ds_sym(size_t a) {
  size_t b = (size_t)ds_mem, p = hpl_par_pool();
  if (a >= b && a < b + sizeof ds_mem) return (1ull << 62) | (a - b);
#ifdef HPL_TASK_RT
  if (ds_is_cell(a)) return (1ull << 62) | (1ull << 40) | (a - (size_t)ds_cmem);
#endif
  if (a >= p && a < p + 128) return (2ull << 62) | (a - p);
  if (a == (size_t)ds_leaf || a == (size_t)ds_parent) return (3ull << 62) | (a == (size_t)ds_parent);
  if (a >= (1ull << 32)) return (3ull << 62) | 2;
  return a;
}

static void ds_name(char* b, size_t n, size_t a) {
  static const char* const jw[] = {"run", "state", "prev", "next", "kind", "in", "out", "c0", "c1", "order", "ran", "w11"};
  static const char* const pw[] = {"lock", "head", "tail", "active", "parked", "wake", "limit", "done", "live", "waiters", "shut", "w11", "w12", "w13", "w14", "w15"};
  size_t bm = (size_t)ds_mem, p = hpl_par_pool();
  if (a >= bm && a < bm + sizeof ds_mem) { size_t o = a - bm; if (o % (DS_W * 8) == 0) snprintf(b, n, "j%zu", o / (DS_W * 8)); else snprintf(b, n, "j%zu.%s", o / (DS_W * 8), jw[o % (DS_W * 8) / 8]); }
  else if (a >= p && a < p + 128) snprintf(b, n, "pool.%s", pw[(a - p) / 8]);
#ifdef HPL_TASK_RT
  else if (ds_is_cell(a)) { static const char* const cw[] = {"header", "value", "imp", "run", "state", "prev", "next", "fn", "src", "kind", "flags", "deps", "nextdep", "w13", "w14", "w15"};
    size_t o = a - (size_t)ds_cmem; snprintf(b, n, "c%zu.%s", o / (DS_CW * 8), cw[o % (DS_CW * 8) / 8]); }
#endif
  else if (a == (size_t)ds_leaf || a == (size_t)ds_parent) snprintf(b, n, "%s", a == (size_t)ds_leaf ? "&leaf" : "&parent");
  else if (a >= (1ull << 32)) snprintf(b, n, "&other");
  else snprintf(b, n, "%zu", a);
}
#ifdef HPL_TSAN_PLAIN
#define hpl_raw_load(a) (*(volatile size_t*)(a))
#define hpl_raw_store(a, v) ((*(volatile size_t*)(a) = (v)), (uint8_t)0)
#define hpl_raw_cas(a, e, n) ((uint8_t)__atomic_compare_exchange_n((size_t*)(a), &(size_t){(e)}, (n), 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST))
#define hpl_raw_call(f, x) (((void (*)(size_t))(f))(x), (uint8_t)0)
#endif
#ifdef HPL_THR_SCHED
#include "sched.h"
#define DS_BODY(j) hs_body(j)
static void ds_fail(const char* fmt, ...) {
  va_list ap; va_start(ap, fmt); vsnprintf(hs_sh->why, sizeof hs_sh->why, fmt, ap); va_end(ap);
  _exit(3);
}
#else
#include <stdarg.h>
#include <time.h>
static void ds_fail(const char* fmt, ...) {
  char b[1024]; va_list ap; va_start(ap, fmt); vsnprintf(b, sizeof b, fmt, ap); va_end(ap);
  fprintf(stderr, "parsched FAIL %s\n", b); fflush(stderr); abort();
}
#define DS_BODY(j) do { long d_ = ds_dead_at(j); if (d_ >= 0) ds_fail("touched-after-join: job %ld's body ran after its join returned", d_); } while (0)
#endif

#ifdef HPL_TASK_RT
static inline lean_object* hpl_task_spawn(lean_object* c, unsigned prio, uint8_t keep);
static inline lean_object* hpl_task_map(lean_object* f, lean_object* t, unsigned prio, uint8_t sync, uint8_t keep, uint8_t io);
static inline lean_object* hpl_task_bind(lean_object* x, lean_object* f, unsigned prio, uint8_t sync, uint8_t keep, uint8_t io);
static inline lean_object* hpl_task_get(lean_object* t);
static inline lean_object* hpl_task_wait_any(lean_object* l);
static inline lean_object* hpl_task_promise_new(void);
static inline void hpl_task_promise_resolve(lean_object* v, lean_object* p);
static inline lean_object* hpl_task_promise_result(lean_object* p);
static inline void hpl_task_release(lean_object* t);
static inline void hpl_task_promise_release(lean_object* p);
#define HPL_TK_OBJS 1
static inline size_t hpl_tk_alloc(size_t bytes, size_t tag, size_t mt) {
  uint32_t id = __atomic_fetch_add(&ds_cn, 1, __ATOMIC_SEQ_CST);
  if (id >= DS_MAXCELLS || bytes > DS_CW * 8) ds_fail("driver: more than %d task cells, or one of %zu bytes", DS_MAXCELLS, bytes);
  lean_object* o = (lean_object*)&ds_cmem[id * DS_CW];
  memset(o, 0, DS_CW * 8);
  lean_set_st_header(o, (unsigned)tag, 0);
  if (mt) o->m_rc = -1;
  INC(ds_clive);
  return (size_t)o;
}
static inline uint8_t hpl_tk_free(size_t o) {
  if (!ds_is_cell(o)) ds_fail("free-once: a task cell outside the arena freed");
  size_t id = ds_cid(o);
  if (INC(ds_cdead[id]) != 1) ds_fail("free-once: task cell %zu freed twice", id);
  memset((void*)o, 0xdb, DS_CW * 8);
  __atomic_sub_fetch(&ds_clive, 1, __ATOMIC_SEQ_CST);
  return 0;
}
static inline uint8_t hpl_tk_inc(size_t a) {
  lean_object* o = (lean_object*)a;
  if (lean_is_scalar(o)) return 0;
  if (!ds_is_cell(a)) { lean_inc(o); return 0; }
  if (__atomic_load_n(&o->m_rc, __ATOMIC_RELAXED) < 0) __atomic_sub_fetch(&o->m_rc, 1, __ATOMIC_RELAXED); else o->m_rc++;
  return 0;
}
static inline uint8_t hpl_tk_dec(size_t a) {
  lean_object* o = (lean_object*)a;
  if (lean_is_scalar(o)) return 0;
  if (!ds_is_cell(a)) { lean_dec(o); return 0; }
  int rc = __atomic_load_n(&o->m_rc, __ATOMIC_RELAXED);
  int last = rc < 0 ? __atomic_add_fetch(&o->m_rc, 1, __ATOMIC_ACQ_REL) == 0 : rc == 1;
  if (!last) { if (rc > 0) o->m_rc = rc - 1; return 0; }
  if (lean_ptr_tag(o) == LeanPromise) hpl_task_promise_release(o); else hpl_task_release(o);
  return 0;
}
static inline uint8_t hpl_tk_mark_mt(size_t a) {
  lean_object* o = (lean_object*)a;
  if (lean_is_scalar(o)) return 0;
  if (!ds_is_cell(a)) { lean_mark_mt(o); return 0; }
  int rc = __atomic_load_n(&o->m_rc, __ATOMIC_RELAXED);
  if (rc > 0) __atomic_store_n(&o->m_rc, -rc, __ATOMIC_RELAXED);
  return 0;
}
enum { T_A, T_B, T_BIND, T_RES, T_FAST, T_INNER, T_OUTER, T_DROP, T_DSRC, T_N };
static uint32_t ds_truns[T_N];
static lean_object* ds_prom[3];
static lean_object* ds_inner;
static size_t ds_tval(size_t in) { return in * 3 + 1; }
static void ds_tran(size_t id) { if (INC(ds_truns[id]) != 1) ds_fail("ran-once: task %zu's body started a second time", id); }
static lean_object* ds_tleaf(lean_object* id, lean_object* in, lean_object* slow, lean_object* u) {
  (void)u;
  ds_tran(lean_unbox(id));
  size_t n = lean_unbox(slow) ? 120 : lean_unbox(in) % 3;
  for (size_t k = 0; k < n; k++) DS_BODY(0);
  return lean_box(ds_tval(lean_unbox(in)));
}
static lean_object* ds_leafc(size_t id, size_t in, int slow) {
  lean_object* c = lean_alloc_closure((void*)ds_tleaf, 4, 3);
  lean_closure_set(c, 0, lean_box(id)); lean_closure_set(c, 1, lean_box(in)); lean_closure_set(c, 2, lean_box((size_t)slow));
  return c;
}
static lean_object* ds_tadd(lean_object* k, lean_object* v) { DS_BODY(0); return lean_box(lean_unbox(v) + lean_unbox(k)); }
static lean_object* ds_addc(size_t k) { lean_object* c = lean_alloc_closure((void*)ds_tadd, 2, 1); lean_closure_set(c, 0, lean_box(k)); return c; }
static lean_object* ds_tbindf(lean_object* v) { DS_BODY(0); return hpl_task_spawn(ds_leafc(T_BIND, lean_unbox(v), 0), 0, 0); }
static lean_object* ds_topt(lean_object* o) {
  DS_BODY(0);
  if (lean_is_scalar(o)) return lean_box(0);
  size_t v = lean_unbox(lean_ctor_get(o, 0));
  lean_dec(o);
  return lean_box(v + 1);
}
static lean_object* ds_optc(void) { return lean_alloc_closure((void*)ds_topt, 1, 0); }
static lean_object* ds_tres(lean_object* i, lean_object* v, lean_object* u) {
  (void)u;
  ds_tran(T_RES);
  DS_BODY(0);
  hpl_task_promise_resolve(v, ds_prom[lean_unbox(i)]);
  return lean_box(0);
}
static lean_object* ds_touter(lean_object* u) {
  (void)u;
  ds_tran(T_OUTER);
  size_t v = lean_unbox(hpl_task_get(ds_inner));
  DS_BODY(0);
  return lean_box(v + 1);
}
static size_t ds_got(lean_object* t) { size_t v = lean_unbox(hpl_task_get(t)); hpl_tk_dec((size_t)t); return v; }
static char ds_tline[256];
static void ds_tasks(void) {
  ds_cn = 0;
  memset(ds_cdead, 0, sizeof ds_cdead); memset(ds_truns, 0, sizeof ds_truns);
  lean_object* a = hpl_task_spawn(ds_leafc(T_A, 5, 0), 0, 0);
  lean_object* b = hpl_task_spawn(ds_leafc(T_B, 6, 1), 0, 0);
  lean_object* m1 = hpl_task_map(ds_addc(10), a, 0, 0, 0, 0);
  lean_object* m2 = hpl_task_map(ds_addc(20), m1, 0, 1, 0, 0);
  lean_object* bd = hpl_task_bind(b, lean_alloc_closure((void*)ds_tbindf, 1, 0), 0, 0, 0, 0);
  ds_prom[0] = hpl_task_promise_new();
  lean_object* d1 = hpl_task_map(ds_optc(), hpl_task_promise_result(ds_prom[0]), 0, 0, 0, 0);
  lean_object* rc = lean_alloc_closure((void*)ds_tres, 3, 2); lean_closure_set(rc, 0, lean_box(0)); lean_closure_set(rc, 1, lean_box(41));
  hpl_tk_dec((size_t)hpl_task_spawn(rc, 0, 1));
  ds_prom[1] = hpl_task_promise_new();
  lean_object* d2 = hpl_task_map(ds_optc(), hpl_task_promise_result(ds_prom[1]), 0, 0, 0, 0);
  hpl_tk_dec((size_t)ds_prom[1]);
  ds_prom[2] = hpl_task_promise_new();
  lean_object* s3 = hpl_task_map(ds_optc(), hpl_task_promise_result(ds_prom[2]), 0, 0, 0, 0);
  lean_object* fast = hpl_task_spawn(ds_leafc(T_FAST, 8, 0), 0, 0);
  static size_t lst[2][3];
  lst[0][1] = (size_t)s3; lst[0][2] = (size_t)lst[1]; lst[1][1] = (size_t)fast; lst[1][2] = (size_t)lean_box(0);
  lean_object* w = hpl_task_wait_any((lean_object*)lst[0]);
  if (w != fast) ds_fail("wait-any: waitAny gave the task of an unresolved promise");
  size_t vw = lean_unbox(hpl_task_get(w));
  hpl_task_promise_resolve(lean_box(7), ds_prom[2]);
  ds_inner = hpl_task_spawn(ds_leafc(T_INNER, 9, 1), 0, 0);
  lean_object* outer = hpl_task_spawn(lean_alloc_closure((void*)ds_touter, 1, 0), 0, 0);
  hpl_tk_dec((size_t)hpl_task_spawn(ds_leafc(T_DROP, 3, 1), 0, 0));
  lean_object* src = hpl_task_spawn(ds_leafc(T_DSRC, 4, 1), 0, 0);
  hpl_tk_inc((size_t)src);
  hpl_tk_dec((size_t)hpl_task_map(ds_addc(1), src, 0, 0, 0, 0));
  hpl_tk_dec((size_t)src);
  size_t v2 = ds_got(m2), vb = ds_got(bd), v1 = ds_got(d1), vd = ds_got(d2), v3 = ds_got(s3), vo = ds_got(outer);
  hpl_tk_dec((size_t)fast); hpl_tk_dec((size_t)ds_inner);
  hpl_tk_dec((size_t)ds_prom[0]); hpl_tk_dec((size_t)ds_prom[2]);
  snprintf(ds_tline, sizeof ds_tline, " tasks %zu %zu %zu %zu %zu %zu %zu", v2, vb, v1, vd, vw, v3, vo);
}
static void ds_tasks_serial(char* b, size_t n) {
  snprintf(b, n, " tasks %zu %zu %zu %zu %zu %zu %zu", ds_tval(5) + 30, ds_tval(ds_tval(6)), (size_t)42, (size_t)0, ds_tval(8), (size_t)8, ds_tval(9) + 1);
}
static void ds_tasks_after(void) {
  for (int i = 0; i < T_N; i++) {
    uint32_t r = LD(ds_truns[i]);
    if (r > 1 || (r == 0 && i != T_DROP && i != T_DSRC)) ds_fail("ran-once: task %d's body ran %u times", i, r);
  }
  if (LD(ds_clive)) ds_fail("leak: %u task cells not freed at rest", LD(ds_clive));
  size_t* p = (size_t*)hpl_par_pool();
  if (LD(p[8]) != 0 || LD(p[9]) != 0) ds_fail("pool: at rest %zu tasks queued or running and %zu getters parked (want 0)", LD(p[8]), LD(p[9]));
}
#else
static char ds_tline[1];
static void ds_tasks(void) { ds_tline[0] = 0; }
static void ds_tasks_serial(char* b, size_t n) { if (n) b[0] = 0; }
static void ds_tasks_after(void) {}
#endif

#define W(j, k) (((size_t*)(j))[k])
static size_t ds_id(size_t j) { return (j - (size_t)ds_mem) / (DS_W * 8); }
static void ds_leaf(size_t j);
static void ds_parent(size_t j);

static size_t ds_new(int kind, size_t in, size_t order) {
  uint32_t id = __atomic_fetch_add(&ds_n, 1, __ATOMIC_SEQ_CST);
  if (id >= DS_MAXJOBS) ds_fail("driver: more than %d jobs", DS_MAXJOBS);
  size_t j = (size_t)&ds_mem[id * DS_W];
  memset((void*)j, 0, DS_W * 8);
  W(j, W_RUN) = kind == K_PARENT ? (size_t)ds_parent : (size_t)ds_leaf;
  W(j, W_KIND) = (size_t)kind; W(j, W_IN) = in; W(j, W_ORDER) = order;
  return j;
}

static size_t ds_leafv(size_t in) { return in * in + 1; }
static size_t ds_serial(int kind, size_t in, size_t d) {
  if (kind != K_PARENT) return ds_leafv(in);
  return d ? ds_serial(K_PARENT, 2 * in + 1, d - 1) + ds_serial(K_PARENT, 2 * in + 2, d - 1) : ds_leafv(2 * in + 1) + ds_leafv(2 * in + 2);
}

static void ds_kill(size_t j) {
  size_t id = ds_id(j);
  ST(ds_dead[id], 1);
  memset((void*)j, 0xdb, DS_W * 8);
}

static size_t ds_joined(size_t j) {
  size_t id = ds_id(j);
  if (LD(ds_runs[id]) != 1) ds_fail("ran-once: job %zu ran %u times when its join returned", id, LD(ds_runs[id]));
  if (!LD(ds_ended[id])) ds_fail("join-early: the join of job %zu returned before its body ended (done before the result)", id);
  size_t r = W(j, W_OUT);
  if (r != ds_want[id]) ds_fail("result: job %zu gave %zu, the serial run %zu", id, r, ds_want[id]);
  ds_kill(j);
  return r;
}

static void ds_release(size_t j) {
  size_t id = ds_id(j);
  if (INC(ds_rel[id]) != 1) ds_fail("release-once: job %zu released %u times", id, LD(ds_rel[id]));
  ds_kill(j);
}

static void ds_leaf(size_t j) {
  DS_BODY(j);
  size_t id = ds_id(j);
  if (W(j, W_RAN)) { ds_release(j); return; }
  if (INC(ds_runs[id]) != 1) ds_fail("ran-once: job %zu started a second time", id);
  size_t in = W(j, W_IN), n = in % 3 + (W(j, W_KIND) == K_SLOW ? 150 : 0);
  for (size_t k = 0; k < n; k++) DS_BODY(j);
  W(j, W_OUT) = ds_leafv(in);
  W(j, W_RAN) = 1;
  DS_BODY(j);
  ST(ds_ended[id], 1);
}

static void ds_parent(size_t j) {
  DS_BODY(j);
  size_t id = ds_id(j);
  if (INC(ds_runs[id]) != 1) ds_fail("ran-once: job %zu started a second time", id);
  size_t in = W(j, W_IN), depth = W(j, W_C0);
  size_t a = depth ? ds_new(K_PARENT, 2 * in + 1, !W(j, W_ORDER)) : ds_new(in % 2 ? K_SLOW : K_LEAF, 2 * in + 1, 0);
  size_t b = depth ? ds_new(K_PARENT, 2 * in + 2, W(j, W_ORDER)) : ds_new(K_LEAF, 2 * in + 2, 0);
  if (depth) { W(a, W_C0) = depth - 1; W(b, W_C0) = depth - 1; }
  ds_want[ds_id(a)] = ds_serial((int)W(a, W_KIND), 2 * in + 1, depth ? depth - 1 : 0);
  ds_want[ds_id(b)] = ds_serial((int)W(b, W_KIND), 2 * in + 2, depth ? depth - 1 : 0);
  hpl_fork(a);
  hpl_fork(b);
  DS_BODY(j);
  size_t r;
  if (W(j, W_ORDER)) { hpl_join(a); r = ds_joined(a); hpl_join(b); r += ds_joined(b); }
  else { hpl_join(b); r = ds_joined(b); hpl_join(a); r += ds_joined(a); }
  W(j, W_OUT) = r;
  DS_BODY(j);
  ST(ds_ended[id], 1);
}

static size_t ds_mk(int kind, size_t in, size_t order, size_t depth) {
  size_t j = ds_new(kind, in, order);
  W(j, W_C0) = depth;
  ds_want[ds_id(j)] = ds_serial(kind, in, depth);
  return j;
}

static size_t ds_dropped(size_t j, uint32_t* out) {
  size_t d = hpl_drop(j), id = ds_id(j);
  if (d == 1) { if (LD(ds_runs[id])) ds_fail("drop: job %zu was off the queue yet ran", id); ds_release(j); }
  else if (d == 3) { if (LD(ds_runs[id]) != 1 || !LD(ds_ended[id])) ds_fail("drop: job %zu done but ran %u times, ended %u", id, LD(ds_runs[id]), LD(ds_ended[id])); ds_release(j); }
  else if (d != 2) ds_fail("drop: job %zu: drop answered %zu", id, d);
  *out = (uint32_t)d;
  return d;
}

static char ds_line[512];
static void ds_program(uint32_t drops[2]) {
  ds_n = 0;
  memset(ds_runs, 0, sizeof ds_runs); memset(ds_ended, 0, sizeof ds_ended); memset(ds_dead, 0, sizeof ds_dead); memset(ds_rel, 0, sizeof ds_rel);
  size_t sum[2] = {0, 0};
  for (int pass = 0; pass < 2; pass++) {
    size_t js[5];
    for (int i = 0; i < 5; i++) js[i] = ds_mk(i == 2 ? K_SLOW : K_LEAF, (size_t)(10 * pass + i), 0, 0);
    for (int i = 1; i < 5; i++) hpl_fork(js[i]);
    ds_leaf(js[0]);
    for (int i = 1; i < 5; i++) { size_t t = pass ? (size_t)i : (size_t)(5 - i); hpl_join(js[t]); sum[pass] += ds_joined(js[t]); }
    sum[pass] += ds_joined(js[0]);
  }
  size_t g = ds_mk(K_PARENT, 3, 1, 1), p1 = ds_mk(K_PARENT, 4, 0, 0), p2 = ds_mk(K_PARENT, 5, 1, 0);
  hpl_fork(g); hpl_fork(p1); hpl_fork(p2);
  hpl_join(p1); size_t n1 = ds_joined(p1);
  hpl_join(g); size_t ng = ds_joined(g);
  hpl_join(p2); size_t n2 = ds_joined(p2);
  size_t d1 = ds_mk(K_SLOW, 7, 0, 0), d2 = ds_mk(K_LEAF, 8, 0, 0), e1 = ds_mk(K_LEAF, 9, 0, 0), e2 = ds_mk(K_SLOW, 11, 0, 0);
  hpl_detach(d1, 0); hpl_detach(d2, 0); hpl_detach(e1, 1); hpl_detach(e2, 1);
  ds_dropped(d2, &drops[0]);
  hpl_join(d1); size_t nd = ds_joined(d1);
  ds_dropped(e2, &drops[1]);
  hpl_join(e1); size_t ne = ds_joined(e1);
  ds_tasks();
  snprintf(ds_line, sizeof ds_line, "loop %zu %zu nested %zu %zu %zu detached %zu dedicated %zu%s", sum[0], sum[1], n1, ng, n2, nd, ne, ds_tline);
}

static void ds_serial_line(char* b, size_t n) {
  size_t s0 = 0, s1 = 0;
  for (size_t i = 0; i < 5; i++) { s0 += ds_leafv(i); s1 += ds_leafv(10 + i); }
  char t[256]; ds_tasks_serial(t, sizeof t);
  snprintf(b, n, "loop %zu %zu nested %zu %zu %zu detached %zu dedicated %zu%s", s0, s1, ds_serial(K_PARENT, 4, 0),
    ds_serial(K_PARENT, 3, 1), ds_serial(K_PARENT, 5, 0), ds_leafv(7), ds_leafv(9), t);
}

static void ds_after(size_t workers, size_t parked) {
  for (uint32_t i = 0; i < ds_n; i++) {
    if (LD(ds_rel[i]) > 1) ds_fail("release-once: job %u released %u times", i, LD(ds_rel[i]));
    if (!LD(ds_dead[i])) ds_fail("release-once: job %u was never released (a dropped job abandoned while running that did not release itself)", i);
    if (LD(ds_runs[i]) > 1) ds_fail("ran-once: job %u ran %u times", i, LD(ds_runs[i]));
    if (!LD(ds_runs[i]) && !LD(ds_rel[i])) ds_fail("ran-once: job %u never ran", i);
  }
  char want[512]; ds_serial_line(want, sizeof want);
  if (strcmp(want, ds_line)) ds_fail("result: the run printed '%s', the serial run '%s'", ds_line, want);
  ds_tasks_after();
  size_t* p = (size_t*)hpl_par_pool();
  if (LD(p[0]) != 0 || LD(p[1]) != 0 || LD(p[2]) != 0)
    ds_fail("pool: at rest the lock is %zu and the queue's ends %#zx, %#zx (want 0)", LD(p[0]), LD(p[1]), LD(p[2]));
  if (LD(p[3]) != workers || LD(p[4]) != parked)
    ds_fail("pool: at rest %zu threads in work and %zu parked; the backend has %zu and %zu", LD(p[3]), LD(p[4]), workers, parked);
}

#ifdef HPL_THR_SCHED
#include <sys/mman.h>
#include <sys/wait.h>
#include <signal.h>

static void ds_print_step(uint32_t k, const hs_step_t* s) {
  static const char* const nm[] = {"load", "store", "cas", "call", "park", "woke", "unpark", "more", "start", "exit", "body"};
  char a[48], x[48], y[48];
  ds_name(a, sizeof a, s->a); ds_name(x, sizeof x, s->x); ds_name(y, sizeof y, s->y);
  switch (s->op) {
    case HS_LOAD: printf("step %u t%u load %s = %s\n", k, s->thr, a, x); break;
    case HS_STORE: printf("step %u t%u store %s := %s\n", k, s->thr, a, x); break;
    case HS_CAS: if (s->ok) printf("step %u t%u cas %s %s -> %s\n", k, s->thr, a, x, y); else printf("step %u t%u cas %s %s: fails, holds %s\n", k, s->thr, a, x, y); break;
    case HS_CALL: printf("step %u t%u call run of %s\n", k, s->thr, a); break;
    case HS_PARK: printf("step %u t%u park on %s while %zu: holds %zu, %s\n", k, s->thr, a, s->x, s->y, s->ok ? "blocks" : "returns at once"); break;
    case HS_WOKE: printf("step %u t%u woke on %s\n", k, s->thr, a); break;
    case HS_UNPARK: printf("step %u t%u unpark %s: %zu woken\n", k, s->thr, a, s->x); break;
    case HS_MORE: printf("step %u t%u more %s: thread t%zu\n", k, s->thr, s->a ? a : "work", s->x); break;
    case HS_START: printf("step %u t%u start %s\n", k, s->thr, s->a ? a : "work"); break;
    case HS_EXIT: printf("step %u t%u exit\n", k, s->thr); break;
    case HS_BODY: printf("step %u t%u body of %s\n", k, s->thr, a); break;
  }
}

static int ds_cmp(const void* a, const void* b) { uint64_t x = *(const uint64_t*)a, y = *(const uint64_t*)b; return x < y ? -1 : x > y; }

static int ds_seed(uint64_t seed) {
  memset(hs_sh, 0, offsetof(hs_shared_t, steps));
  fflush(stdout);
  pid_t pid = fork();
  if (pid < 0) { perror("fork"); exit(2); }
  if (pid == 0) {
    alarm(20);
    hs_init(seed);
    ds_program(hs_sh->drops);
    int parked = hs_quiesce(hpl_par_pool() + 40);
    ds_after(hs_workers(), (size_t)parked);
    snprintf(hs_sh->out, sizeof hs_sh->out, "%s", ds_line);
    _exit(0);
  }
  int st;
  waitpid(pid, &st, 0);
  if (WIFEXITED(st) && WEXITSTATUS(st) == 0) return 0;
  if (!hs_sh->why[0]) {
    if (WIFSIGNALED(st)) snprintf(hs_sh->why, sizeof hs_sh->why, "crash: signal %d (%s)", WTERMSIG(st), WTERMSIG(st) == SIGALRM ? "a hang: 20 s" : strsignal(WTERMSIG(st)));
    else snprintf(hs_sh->why, sizeof hs_sh->why, "crash: exit %d", WEXITSTATUS(st));
  }
  return 1;
}

uint32_t hpl_sched_main(uint32_t argc) {
  (void)argc;
  hs_sh = mmap(0, sizeof(hs_shared_t), PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
  if (hs_sh == MAP_FAILED) { perror("mmap"); return 2; }
  const char* e = getenv("HPL_SCHED_SEEDS");
  unsigned long long first = 1, count = 1;
  if (e) sscanf(e, "%llu %llu", &first, &count);
  int all = getenv("HPL_SCHED_ALL") != 0, trace = getenv("HPL_SCHED_TRACE") != 0;
  char want[512]; ds_serial_line(want, sizeof want);
  uint64_t* hs = malloc(sizeof(uint64_t) * (count ? count : 1));
  unsigned long long fails = 0, steps = 0, smax = 0, firstfail = 0;
  unsigned lim[5] = {0}, stays[2] = {0}, drops[2][4] = {{0}};
  char ids[16][32] = {{0}}; unsigned idn[16] = {0};
  for (unsigned long long s = first; s < first + count; s++) {
    int bad = ds_seed(s);
    hs[s - first] = hs_sh->hash;
    steps += hs_sh->nsteps; if (hs_sh->nsteps > smax) smax = hs_sh->nsteps;
    if (hs_sh->limit <= 4) lim[hs_sh->limit]++;
    stays[hs_sh->stays & 1]++;
    if (!bad) { drops[0][hs_sh->drops[0] & 3]++; drops[1][hs_sh->drops[1] & 3]++; }
    if (!bad && strcmp(hs_sh->out, want)) { bad = 1; snprintf(hs_sh->why, sizeof hs_sh->why, "result: '%s', serial '%s'", hs_sh->out, want); }
    if (bad || trace) {
      if (bad) {
        char id[32]; size_t m = strcspn(hs_sh->why, ":"); snprintf(id, sizeof id, "%.*s", (int)(m < 31 ? m : 31), hs_sh->why);
        int f = 0; while (f < 15 && ids[f][0] && strcmp(ids[f], id)) f++;
        if (!ids[f][0]) snprintf(ids[f], sizeof ids[f], "%s", id);
        idn[f]++;
        if (!fails) firstfail = s;
      }
      if (!fails || trace) {
        printf("parsched %s seed=%llu limit=%u stays=%u stick=%u early=%u steps=%u why=%s\n", bad ? "FAIL" : "run", s, hs_sh->limit, hs_sh->stays,
          hs_sh->stick, hs_sh->early, hs_sh->nsteps, bad ? hs_sh->why : "-");
        for (uint32_t k = 0; k < hs_sh->nsteps; k++) ds_print_step(k, &hs_sh->steps[k]);
        printf("parsched end seed=%llu\n", s);
      }
      if (bad) fails++;
      if (bad && !all) break;
    }
  }
  unsigned long long ran = fails && !all ? firstfail - first + 1 : count;
  qsort(hs, ran, sizeof *hs, ds_cmp);
  unsigned long long distinct = ran ? 1 : 0;
  for (unsigned long long i = 1; i < ran; i++) distinct += hs[i] != hs[i - 1];
  char hist[512] = ""; size_t hl = 0;
  for (int f = 0; f < 16 && ids[f][0]; f++) hl += (size_t)snprintf(hist + hl, sizeof hist - hl, "%s%s:%u", f ? "," : "", ids[f], idn[f]);
  printf("parsched %s seeds=%llu first=%llu failures=%llu first_failure=%llu ids=%s distinct_schedules=%llu steps_total=%llu steps_max=%llu "
    "limits=1:%u,2:%u,3:%u,4:%u stays=0:%u,1:%u drop_detached=queued:%u,running:%u,done:%u drop_dedicated=running:%u,done:%u\n",
    fails ? "FAIL" : "ok", ran, first, fails, fails ? firstfail : 0, hl ? hist : "-", distinct, steps, smax, lim[1], lim[2], lim[3], lim[4],
    stays[0], stays[1], drops[0][1], drops[0][2], drops[0][3], drops[1][2], drops[1][3]);
  fflush(stdout);
  return fails ? 1 : 0;
}
#else
uint32_t hpl_sched_main(uint32_t argc) {
  (void)argc;
  const char* e = getenv("HPL_SCHED_ITERS");
  long n = e ? atol(e) : 100;
  unsigned drops[2][4] = {{0}};
  for (long i = 0; i < n; i++) {
    uint32_t d[2];
    ds_program(d);
    drops[0][d[0] & 3]++; drops[1][d[1] & 3]++;
    size_t* p = (size_t*)hpl_par_pool();
    struct timespec t0, t; clock_gettime(CLOCK_MONOTONIC, &t0);
    for (;;) {
      int rest = LD(p[3]) == 0;
      for (uint32_t k = 0; k < ds_n; k++) rest = rest && LD(ds_dead[k]);
#ifdef HPL_TASK_RT
      rest = rest && LD(ds_clive) == 0 && LD(p[8]) == 0;
#endif
      if (rest) break;
      clock_gettime(CLOCK_MONOTONIC, &t);
      if (t.tv_sec - t0.tv_sec > 10) ds_fail("rest: 10 s after the run %zu threads are in work, or a dropped job was not released", LD(p[3]));
      struct timespec ms = {0, 100000}; nanosleep(&ms, 0);
    }
    ds_after(0, 0);
  }
  printf("parsched-lean ok iters=%ld threads=%s drop_detached=queued:%u,running:%u,done:%u drop_dedicated=running:%u,done:%u\n", n,
    getenv("HPL_THREADS") ? getenv("HPL_THREADS") : "-", drops[0][1], drops[0][2], drops[0][3], drops[1][2], drops[1][3]);
  fflush(stdout);
  return 0;
}
#endif
