#define main hpl_program_main
#include HPL_C
#undef main
#include <stdio.h>
int main(void) {
  lean_initialize_runtime_module();
  lean_object* o = lean_cstr_to_nat("123456789012345678901234567890");
  lean_inc(o);
  lean_object* r = hpl_ensure_exclusive(o);
  int ok = !lean_is_scalar(r) && r != o && lean_is_exclusive(r) && lean_is_exclusive(o) && lean_nat_dec_eq(r, o);
  printf("%s\n", ok ? "ok" : "bad");
  return !ok;
}
