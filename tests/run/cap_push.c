#include <lean/lean.h>
#include <stdio.h>
void lean_initialize_runtime_module(void);
static int bad = 0;
#define CK(what, before, after) do { if ((after) < (before)) { bad = 1; printf("FAIL %s: capacity %zu -> %zu\n", what, (size_t)(before), (size_t)(after)); } } while (0)
int main(void) {
  lean_initialize_runtime_module();
  for (size_t cap = 0; cap < 70; cap++) for (size_t n = 0; n <= cap; n++) for (int shared = 0; shared < 2; shared++) {
    lean_object* a = lean_mk_empty_array_with_capacity(lean_box(cap));
    for (size_t i = 0; i < n; i++) a = lean_array_push(a, lean_box(i));
    size_t c0 = lean_array_capacity(a);
    if (shared) lean_inc(a);
    lean_object* r = lean_array_push(a, lean_box(7));
    CK(shared ? "array shared" : "array exclusive", c0, lean_array_capacity(r));
    lean_object* b = lean_mk_empty_byte_array(lean_box(cap));
    for (size_t i = 0; i < n; i++) b = lean_byte_array_push(b, (uint8_t)i);
    c0 = lean_sarray_capacity(b);
    if (shared) lean_inc(b);
    r = lean_byte_array_push(b, 7);
    CK(shared ? "bytes shared" : "bytes exclusive", c0, lean_sarray_capacity(r));
    lean_object* f = lean_mk_empty_float_array(lean_box(cap));
    for (size_t i = 0; i < n; i++) f = lean_float_array_push(f, 1.0);
    c0 = lean_sarray_capacity(f);
    if (shared) lean_inc(f);
    r = lean_float_array_push(f, 2.0);
    CK(shared ? "floats shared" : "floats exclusive", c0, lean_sarray_capacity(r));
  }
  printf(bad ? "some push lowered the capacity\n" : "no runtime push returns less capacity than its argument's (Array, ByteArray, FloatArray; capacities 0..69, every size, exclusive and shared)\n");
  return bad;
}
