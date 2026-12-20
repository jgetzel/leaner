#include <lean/lean.h>
uint64_t stagger_probe(lean_object* u) { (void)u; return ((size_t)mi_malloc_small(1024) & 0xffff) >> 10; }
