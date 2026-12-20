#include <lean/lean.h>
#ifdef HPL_RUNTIME_HPL
size_t hpl_rt_live_blocks(void);
void hpl_rt_free_object(lean_object* o);
#define HPL_LIVE_FREE hpl_rt_free_object
#else
#include <lean/mimalloc.h>
#define HPL_LIVE_FREE lean_free_object

static bool hpl_count(const mi_heap_t* h, const mi_heap_area_t* a, void* b, size_t sz, void* arg) {
  (void)h; (void)a; (void)sz;
  if (b) ++*(size_t*)arg;
  return true;
}
#endif

__attribute__((weak)) _Thread_local lean_object* hpl_abuf_slot = (lean_object*)1;
#define HPL_LIVE_POOL_CLASSES (256 / 8)
typedef struct { lean_object* head[HPL_LIVE_POOL_CLASSES]; size_t room; int key; } hpl_live_pool_t;
__attribute__((weak)) _Thread_local hpl_live_pool_t hpl_pool;
static void hpl_live_pool_drain(void) {
  for (unsigned i = 0; i < HPL_LIVE_POOL_CLASSES; i++) {
    lean_object* o = hpl_pool.head[i]; hpl_pool.head[i] = NULL;
    while (o) {
      lean_object* n = *(lean_object**)((char*)o + sizeof(lean_object));
      hpl_pool.room += (size_t)(i + 1) * 8;
      lean_free_small_object(o);
      o = n;
    }
  }
}

LEAN_EXPORT lean_obj_res hpl_live_blocks(lean_obj_arg w) {
  (void)w;
  lean_object* k = hpl_abuf_slot;
  if ((size_t)k > 1) { hpl_abuf_slot = NULL; HPL_LIVE_FREE(k); }
  hpl_live_pool_drain();
#ifdef HPL_RUNTIME_HPL
  size_t n = hpl_rt_live_blocks();
#else
  size_t n = 0;
  mi_heap_visit_blocks(mi_heap_main(), true, hpl_count, &n);
#endif
  return lean_io_result_mk_ok(lean_usize_to_nat(n));
}

LEAN_EXPORT lean_obj_res hpl_addr(b_lean_obj_arg a, lean_obj_arg w) {
  (void)w;
  return lean_io_result_mk_ok(lean_usize_to_nat((size_t)a));
}

LEAN_EXPORT lean_obj_res hpl_io_tick(uint64_t x) {
  return lean_io_result_mk_ok(lean_box_uint64(x * 3 + 1));
}

LEAN_EXPORT lean_obj_res hpl_io_check(uint64_t x) {
  if (x % 7 == 0) return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("hpl_io_check: multiple of 7")));
  return lean_io_result_mk_ok(lean_box_uint64(x + 1));
}
