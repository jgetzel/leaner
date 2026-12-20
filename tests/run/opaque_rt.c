#include <lean/lean.h>
#include <stdio.h>
#include <stdlib.h>

enum { K_CTOR, K_CLOSURE, K_ARRAY, K_SARRAY, K_STRING, K_MPZ, K_THUNK, K_TASK, K_REF, K_PROMISE, K_OTHER, K_N };
static const char *const kname[K_N] = {"ctor", "closure", "array", "sarray", "string", "mpz", "thunk", "task", "ref", "promise", "other"};

typedef struct { lean_object *o; int rc; } ent;
typedef struct { ent *e; size_t n, cap; size_t kind[K_N]; } walk_t;

static void walk(walk_t *w, lean_object *o) {
  if (lean_is_scalar(o)) return;
  for (size_t i = 0; i < w->n; i++) if (w->e[i].o == o) return;
  if (w->n == w->cap) {
    w->cap = w->cap ? 2 * w->cap : 64;
    w->e = realloc(w->e, w->cap * sizeof(ent));
    if (!w->e) abort();
  }
  w->e[w->n++] = (ent){o, o->m_rc};
  unsigned tag = lean_ptr_tag(o);
  if (tag <= LeanMaxCtorTag) {
    w->kind[K_CTOR]++;
    for (unsigned i = 0; i < lean_ctor_num_objs(o); i++) walk(w, lean_ctor_get(o, i));
  } else if (tag == LeanClosure) {
    w->kind[K_CLOSURE]++;
    for (unsigned i = 0; i < lean_closure_num_fixed(o); i++) walk(w, lean_closure_arg_cptr(o)[i]);
  } else if (tag == LeanArray) {
    w->kind[K_ARRAY]++;
    for (size_t i = 0; i < lean_array_size(o); i++) walk(w, lean_array_get_core(o, i));
  } else if (tag == LeanScalarArray) {
    w->kind[K_SARRAY]++;
  } else if (tag == LeanString) {
    w->kind[K_STRING]++;
  } else if (tag == LeanMPZ) {
    w->kind[K_MPZ]++;
  } else if (tag == LeanThunk) {
    w->kind[K_THUNK]++;
    lean_object *v = lean_to_thunk(o)->m_value, *c = lean_to_thunk(o)->m_closure;
    if (v) walk(w, v);
    if (c) walk(w, c);
  } else if (tag == LeanTask) {
    w->kind[K_TASK]++;
    lean_object *v = lean_to_task(o)->m_value;
    lean_task_imp *imp = lean_to_task(o)->m_imp;
    if (v) walk(w, v);
    if (imp && imp->m_closure) walk(w, imp->m_closure);
  } else if (tag == LeanRef) {
    w->kind[K_REF]++;
    if (lean_to_ref(o)->m_value) walk(w, lean_to_ref(o)->m_value);
  } else if (tag == LeanPromise) {
    w->kind[K_PROMISE]++;
    if (lean_to_promise(o)->m_result) walk(w, (lean_object *)lean_to_promise(o)->m_result);
  } else {
    w->kind[K_OTHER]++;
  }
}

static void report(const char *what, unsigned id, const walk_t *w, size_t mt, size_t persistent) {
  fprintf(stderr, "oprt %s shape=%u scn=%u objects=%zu", what, id / 16, id % 16, w->n);
  for (int k = 0; k < K_N; k++) fprintf(stderr, " %s=%zu", kname[k], w->kind[k]);
  fprintf(stderr, " mt=%zu persistent=%zu\n", mt, persistent);
}

static void violation(const char *what, unsigned id, const walk_t *w, size_t i) {
  fprintf(stderr, "FAIL oprt %s shape=%u scn=%u: object %zu of %zu (tag %u) had m_rc %d, now %d\n", what, id / 16, id % 16, i, w->n,
          lean_ptr_tag(w->e[i].o), w->e[i].rc, w->e[i].o->m_rc);
  abort();
}

static void mark_mt_checked(unsigned id, lean_object *root) {
  walk_t w = {0};
  walk(&w, root);
  lean_mark_mt(root);
  size_t mt = 0, persistent = 0;
  for (size_t i = 0; i < w.n; i++) {
    int before = w.e[i].rc, after = w.e[i].o->m_rc;
    if (before > 0 ? after != -before : after != before) violation("mark_mt", id, &w, i);
    if (after < 0) mt++; else persistent++;
  }
  report("mark_mt", id, &w, mt, persistent);
  free(w.e);
}

lean_object *volatile oprt_kept[256];
static size_t nkept;

static void mark_persistent_checked(unsigned id, lean_object *root) {
  walk_t w = {0};
  walk(&w, root);
  lean_mark_persistent(root);
  oprt_kept[nkept++] = root;
  for (size_t i = 0; i < w.n; i++) if (w.e[i].o->m_rc != 0) violation("mark_persistent", id, &w, i);
  report("mark_persistent", id, &w, 0, w.n);
  free(w.e);
}

static uint64_t apply_unit(lean_object *f) {
  lean_object *r = lean_apply_1(f, lean_box(0));
  uint64_t v = lean_unbox_uint64(r);
  lean_dec(r);
  return v;
}

LEAN_EXPORT lean_obj_res opaque_rt_mark_mt(uint32_t id, lean_obj_arg f) {
  mark_mt_checked(id, f);
  return lean_io_result_mk_ok(lean_box_uint64(apply_unit(f)));
}

LEAN_EXPORT lean_obj_res opaque_rt_mark_persistent(uint32_t id, lean_obj_arg f) {
  mark_persistent_checked(id, f);
  return lean_io_result_mk_ok(lean_box_uint64(apply_unit(f)));
}

LEAN_EXPORT lean_obj_res opaque_rt_ref_mark_mt(uint32_t id, lean_obj_arg r) {
  mark_mt_checked(id, r);
  lean_object *f = lean_st_ref_get(r);
  lean_dec(r);
  return lean_io_result_mk_ok(lean_box_uint64(apply_unit(f)));
}

LEAN_EXPORT lean_obj_res opaque_rt_ref_mark_persistent(uint32_t id, lean_obj_arg r) {
  mark_persistent_checked(id, r);
  return lean_io_result_mk_ok(lean_box_uint64(apply_unit(lean_st_ref_get(r))));
}
