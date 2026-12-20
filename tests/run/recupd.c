#include <lean/lean.h>
extern void *__real_lean_alloc_small_object_core(unsigned), *__real_mi_malloc(size_t);
static uint64_t n_small, b_small, n_obj, b_obj;
void *__wrap_lean_alloc_small_object_core(unsigned sz) { n_small++; b_small += sz; return __real_lean_alloc_small_object_core(sz); }
void *__wrap_mi_malloc(size_t sz) { n_obj++; b_obj += sz; return __real_mi_malloc(sz); }
LEAN_EXPORT lean_obj_res recupd_count(uint8_t which, lean_obj_arg w) {
  (void)w;
  return lean_io_result_mk_ok(lean_box_uint64(which == 0 ? n_small : which == 1 ? b_small : which == 2 ? n_obj : b_obj));
}
