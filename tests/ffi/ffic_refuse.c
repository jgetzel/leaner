#include <lean/lean.h>
LEAN_EXPORT lean_obj_res lean_io_process_get_pid(lean_obj_arg w);
LEAN_EXPORT lean_obj_res ffic_unused_pid(lean_obj_arg w) { return lean_io_process_get_pid(w); }
