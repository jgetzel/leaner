#include <stdint.h>
int __cxa_guard_acquire(int64_t* g);
void __cxa_guard_release(int64_t* g);
static int64_t guard;
static uint32_t base;
uint32_t cl_guarded(uint32_t x) {
  if (__cxa_guard_acquire(&guard)) { base = 1; __cxa_guard_release(&guard); }
  return x + base;
}
