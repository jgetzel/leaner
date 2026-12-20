#include <lean/lean.h>
#include <pthread.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <stdatomic.h>
void lean_initialize_thread(void);
void lean_finalize_thread(void);
typedef struct { uint64_t v; lean_object* held; } box_t;
static uint64_t live = 0;
static void box_fin(void* p) { box_t* b = p; lean_dec(b->held); free(b); live--; }
static uint64_t each_count = 0;
static void box_each(void* p, b_lean_obj_arg f) { box_t* b = p; each_count++; lean_inc(f); lean_inc(b->held); lean_dec(lean_apply_1(f, b->held)); }
static lean_external_class* box_class = NULL;
LEAN_EXPORT lean_obj_res ffi_box_new(uint64_t v, lean_obj_arg held, lean_obj_arg w) {
  if (box_class == NULL) box_class = lean_register_external_class(box_fin, box_each);
  box_t* b = malloc(sizeof(box_t)); b->v = v; b->held = lean_array_push(held, lean_mk_string("z")); live++;
  return lean_io_result_mk_ok(lean_alloc_external(box_class, b));
}
LEAN_EXPORT uint64_t ffi_box_get(b_lean_obj_arg o) { box_t* b = lean_get_external_data(o); return b->v + lean_array_size(b->held); }
LEAN_EXPORT uint64_t ffi_box_apply(b_lean_obj_arg o, lean_obj_arg f) {
  box_t* b = lean_get_external_data(o);
  lean_object* r = lean_apply_1(f, lean_box_uint64(b->v));
  uint64_t x = lean_unbox_uint64(r); lean_dec(r); return x;
}
LEAN_EXPORT lean_obj_res ffi_fail(b_lean_obj_arg msg, lean_obj_arg w) { lean_inc(msg); return lean_io_result_mk_error(lean_mk_io_user_error(msg)); }
LEAN_EXPORT uint64_t ffi_live(lean_obj_arg u) { return live; }
LEAN_EXPORT uint64_t ffi_each_count(lean_obj_arg u) { return each_count; }
LEAN_EXPORT uint64_t ffi_bits(double d) {
  return lean_float_to_bits(d) + lean_float32_to_bits(lean_float32_of_bits(0x7fa00000u)) + lean_float_isnan(lean_float_of_bits(0x7ff0000000000001ull)) +
    2 * lean_float_isinf(d) + 4 * lean_float_isfinite(d) + 8 * lean_float32_isnan((float)d) + 16 * lean_float32_isinf((float)d) + 32 * lean_float32_isfinite((float)d);
}
static size_t un(lean_object* o) { size_t v = lean_unbox(o); return v; }
LEAN_EXPORT lean_obj_res ffi_apply_parts(lean_obj_arg f) {
  lean_inc(f); lean_inc(f);
  lean_object* g = lean_apply_1(f, lean_box(1));
  size_t r1 = un(lean_apply_2(g, lean_box(2), lean_box(3)));
  lean_object* as[3] = { lean_box(4), lean_box(5), lean_box(6) };
  size_t r2 = un(lean_apply_n(f, 3, as));
  lean_object* h = lean_apply_2(f, lean_box(7), lean_box(8));
  lean_inc(h);
  size_t r3 = un(lean_apply_1(h, lean_box(9)));
  size_t r4 = un(lean_apply_1(h, lean_box(0)));
  return lean_box(r1 * 1000000 + r2 * 1000 + r3 + r4 * 7);
}
LEAN_EXPORT lean_obj_res ffi_apply_over(lean_obj_arg f) {
  lean_inc(f);
  size_t a = un(lean_apply_2(f, lean_box(5), lean_box(6)));
  size_t b = un(lean_apply_2(f, lean_box(1), lean_box(6)));
  return lean_box(a * 1000 + b);
}
LEAN_EXPORT lean_obj_res ffi_apply_many(lean_obj_arg f) {
  lean_object* as[18];
  for (int i = 0; i < 18; i++) as[i] = lean_box(i + 1);
  lean_inc(f); lean_inc(f);
  size_t a = un(lean_apply_m(f, 18, as));
  lean_object* g = lean_apply_n(f, 17, as);
  size_t b = un(lean_apply_1(g, lean_box(100)));
  lean_object* h = lean_apply_n(f, 5, as);
  size_t c = un(lean_apply_m(h, 13, as + 5));
  return lean_box(a * 1000000 + b + c * 3);
}
static lean_object* str(const char* s) { return lean_mk_string(s); }
static lean_object* acc(lean_object* r, lean_object* x) { r = lean_string_append(r, x); lean_dec(x); return lean_string_push(r, ' '); }
static void strs(lean_object** as, int n, char c) {
  for (int i = 0; i < n; i++) { char b[8] = { c, (char)('a' + i), 0 }; as[i] = str(b); }
}
static lean_object* c_cat(lean_object* a, lean_object* b) { lean_object* r = lean_string_append(a, b); lean_dec(b); return r; }
static lean_object* c_over(lean_object* a) { lean_object* c = lean_alloc_closure((void*)c_cat, 2, 1); lean_closure_set(c, 0, a); return c; }
LEAN_EXPORT lean_obj_res ffi_apply_objs(lean_obj_arg f, lean_obj_arg o, lean_obj_arg m) {
  lean_object* r = str("");
  lean_object* xs = lean_array_push(lean_array_push(lean_mk_empty_array(), str("e0")), str("e1"));
  lean_inc(f);
  lean_object* g = lean_apply_1(f, str("a"));
  lean_inc(xs);
  r = acc(r, lean_apply_2(g, str("b"), xs));
  lean_object* h = lean_apply_1(f, str("c"));
  lean_inc(h); lean_inc(xs);
  r = acc(r, lean_apply_2(h, str("d"), xs));
  r = acc(r, lean_apply_2(h, str("e"), xs));
  lean_inc(o);
  r = acc(r, lean_apply_2(o, str("xy"), str("z")));
  r = acc(r, lean_apply_2(o, str("x"), str("w")));
  lean_object* ov = lean_alloc_closure((void*)c_over, 1, 0);
  lean_inc(ov);
  r = acc(r, lean_apply_2(ov, str("o1"), str("o2")));
  r = acc(r, lean_apply_2(ov, str("o3"), str("o4")));
  lean_object* as[18];
  lean_inc(m);
  strs(as, 18, 'p'); r = acc(r, lean_apply_m(m, 18, as));
  strs(as, 18, 'q'); lean_object* k = lean_apply_n(m, 5, as); r = acc(r, lean_apply_m(k, 13, as + 5));
  lean_object* z = lean_apply_1(lean_box(0), str("dropped"));
  lean_object* t = str(lean_is_scalar(z) && lean_unbox(z) == 0 ? "scalar" : "?");
  r = lean_string_append(r, t); lean_dec(t);
  return r;
}
static int once_runs;
#define FFI_ONCE(T, n, v) static T once_##n##_v; static lean_once_cell_t once_##n##_c = LEAN_ONCE_CELL_INITIALIZER; \
  static T once_##n##_init(void) { once_runs++; return v; }
FFI_ONCE(lean_object*, obj, lean_mk_string("once"))
FFI_ONCE(uint8_t, u8, 200)
FFI_ONCE(uint16_t, u16, 60000)
FFI_ONCE(uint32_t, u32, 4000000000u)
FFI_ONCE(uint64_t, u64, (1ull << 63) + 5)
FFI_ONCE(size_t, usize, 123456789)
FFI_ONCE(float, f32, 1.5f)
FFI_ONCE(double, f64, 2.25)
#define FFI_RACE 8
static atomic_int race_go, race_runs;
static uint64_t race_n_v; static lean_once_cell_t race_n_c = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* race_o_v; static lean_once_cell_t race_o_c = LEAN_ONCE_CELL_INITIALIZER;
static void race_wait(void) { for (volatile int i = 0; i < 200000; i++) {} }
static uint64_t race_n_init(void) { atomic_fetch_add(&race_runs, 1); race_wait(); return 77; }
static lean_object* race_o_init(void) { atomic_fetch_add(&race_runs, 1); race_wait(); return lean_mk_string("raced"); }
static void* race_thread(void* p) {
  int* ok = p;
  lean_initialize_thread();
  atomic_fetch_add(&race_go, 1);
  while (atomic_load(&race_go) < FFI_RACE) {}
  uint64_t n = lean_uint64_once(&race_n_v, &race_n_c, race_n_init);
  lean_object* s = lean_obj_once(&race_o_v, &race_o_c, race_o_init);
  *ok = n == 77 && strcmp(lean_string_cstr(s), "raced") == 0 && lean_is_persistent(s);
  lean_finalize_thread();
  return NULL;
}
LEAN_EXPORT lean_obj_res ffi_once(lean_obj_arg u) {
  (void)u;
  char b[512];
  int n = 0;
  for (int k = 0; k < 2; k++) {
    lean_object* o = lean_obj_once(&once_obj_v, &once_obj_c, once_obj_init);
    n += snprintf(b + n, sizeof b - n, "%s%s %u %u %u %llu %zu %g %g runs %d persistent %d", k ? " " : "", lean_string_cstr(o),
      (unsigned)lean_uint8_once(&once_u8_v, &once_u8_c, once_u8_init), (unsigned)lean_uint16_once(&once_u16_v, &once_u16_c, once_u16_init),
      (unsigned)lean_uint32_once(&once_u32_v, &once_u32_c, once_u32_init),
      (unsigned long long)lean_uint64_once(&once_u64_v, &once_u64_c, once_u64_init), lean_usize_once(&once_usize_v, &once_usize_c, once_usize_init),
      (double)lean_float32_once(&once_f32_v, &once_f32_c, once_f32_init), lean_float_once(&once_f64_v, &once_f64_c, once_f64_init), once_runs,
      (int)lean_is_persistent(o));
  }
  pthread_t t[FFI_RACE];
  int ok[FFI_RACE] = {0}, started = 0, good = 0;
  for (int i = 0; i < FFI_RACE; i++) if (pthread_create(&t[i], NULL, race_thread, &ok[i]) == 0) started++; else break;
  if (started < FFI_RACE) atomic_fetch_add(&race_go, FFI_RACE - started);
  for (int i = 0; i < started; i++) { pthread_join(t[i], NULL); good += ok[i]; }
  snprintf(b + n, sizeof b - n, " race %d/%d runs %d", good, FFI_RACE, atomic_load(&race_runs));
  return lean_mk_string(b);
}
static lean_object* c_add3(lean_object* k, lean_object* a, lean_object* b) { return lean_box(un(k) + 10 * un(a) + 100 * un(b)); }
LEAN_EXPORT lean_obj_res ffi_mk_adder(lean_obj_arg k) {
  lean_object* c = lean_alloc_closure((void*)c_add3, 3, 1);
  lean_closure_set(c, 0, k);
  return c;
}
typedef struct { lean_object* f; size_t x, r; } ffi_job_t;
static void* ffi_thread(void* p) {
  ffi_job_t* j = p;
  lean_initialize_thread();
  j->r = un(lean_apply_1(j->f, lean_box(j->x)));
  lean_finalize_thread();
  return NULL;
}
LEAN_EXPORT lean_obj_res ffi_on_thread(lean_obj_arg f, b_lean_obj_arg x) {
  lean_mark_mt(f);
  ffi_job_t j = { f, lean_unbox(x), 0 };
  pthread_t t;
  if (pthread_create(&t, NULL, ffi_thread, &j) != 0) { lean_dec(f); return lean_box(0); }
  pthread_join(t, NULL);
  return lean_box(j.r);
}
