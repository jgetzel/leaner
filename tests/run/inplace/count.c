#include <stdio.h>
#include <stddef.h>
static unsigned long allocs, bytes;
#define W1(F) extern void *__real_##F(size_t); void *__wrap_##F(size_t sz) { allocs++; bytes += sz; return __real_##F(sz); }
W1(mi_malloc) W1(mi_malloc_small) W1(mi_zalloc) W1(mi_zalloc_small)
extern void *__real_lean_alloc_small_object_core(unsigned);
void *__wrap_lean_alloc_small_object_core(unsigned sz) { allocs++; bytes += sz; return __real_lean_alloc_small_object_core(sz); }
extern void *__real_mi_calloc(size_t, size_t);
void *__wrap_mi_calloc(size_t n, size_t sz) { allocs++; bytes += n * sz; return __real_mi_calloc(n, sz); }
extern void *__real_mi_realloc(void *, size_t);
void *__wrap_mi_realloc(void *p, size_t sz) { allocs++; bytes += sz; return __real_mi_realloc(p, sz); }
__attribute__((destructor)) static void report(void) { fprintf(stderr, "inplace-count allocs=%lu bytes=%lu\n", allocs, bytes); }
