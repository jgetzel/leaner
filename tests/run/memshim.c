#include <lean/lean.h>
#include <stdlib.h>

void* mi_malloc(size_t n) { return malloc(n); }
void mi_free(void* p) { free(p); }
void mi_free_size(void* p, size_t n) { (void)n; free(p); }
size_t malloc_usable_size(void* p);
size_t mi_usable_size(const void* p) { return malloc_usable_size((void*)p); }
lean_object* lean_alloc_small_object_core(unsigned sz) {
  lean_object* o = (lean_object*)malloc(sz);
  if (!o) lean_internal_panic_out_of_memory();
  o->m_cs_sz = sz;
  return o;
}
