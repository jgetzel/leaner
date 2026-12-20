#include <lean/lean.h>
#include <string.h>

LEAN_EXPORT lean_obj_res ffic_lib_greet(b_lean_obj_arg n, lean_obj_arg w) {
  char buf[64] = "hello ";
  strncat(buf, lean_string_cstr(n), sizeof buf - strlen(buf) - 1);
  lean_object *t = lean_mk_string(buf);
  lean_object *u = lean_mk_string(lean_string_cstr(t));
  lean_dec(t);
  return lean_io_result_mk_ok(u);
}
