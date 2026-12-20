#include <lean/lean.h>
#include <stdio.h>

LEAN_EXPORT lean_obj_res ffic_lib_greet(b_lean_obj_arg n, lean_obj_arg w) {
  printf("hello %s\n", lean_string_cstr(n));
  return lean_io_result_mk_ok(lean_mk_string(""));
}
