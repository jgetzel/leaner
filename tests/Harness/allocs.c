#include <lean/lean.h>
#include <stdio.h>
extern void *__real_lean_alloc_small_object_core(unsigned);
static unsigned long hpl_allocs;
void *__wrap_lean_alloc_small_object_core(unsigned sz) { hpl_allocs++; return __real_lean_alloc_small_object_core(sz); }
__attribute__((destructor)) static void hpl_allocs_print(void) { fprintf(stderr, "allocs %lu\n", hpl_allocs); }
