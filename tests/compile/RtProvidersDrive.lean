import Leaner.Annot.Expect
import Harness.Drive
import Hpl.Back.Rt
import Hpl.Back.RtStart
import Hpl.Front.PrimSym
open Harness.Base Harness.Drive

def provided : List String :=
  (Hpl.RtStart.renameList true true).map (·.1) ++ Hpl.Prim.bignum.map (·.1) ++ (Hpl.Prim.redirects (·.on true true)).map (·.1)

def missing : List String :=
  ((Hpl.Rt.table.toList.filter fun (s, _, p) => p == "hplrt" && !provided.contains s).map (·.1)).toArray.qsort (· < ·) |>.toList

def pinned : List String :=
  ["lean_alloc_mpz",
   "lean_byteslice_beq",
   "lean_dbg_stack_trace",
   "lean_decode_io_error",
   "lean_extract_mpz_value",
   "lean_float32_frexp",
   "lean_float32_scaleb",
   "lean_float_frexp",
   "lean_float_scaleb",
   "lean_int_trailing_zeros",
   "lean_io_basemutex_lock",
   "lean_io_basemutex_new",
   "lean_io_basemutex_try_lock",
   "lean_io_basemutex_unlock",
   "lean_io_baserecmutex_lock",
   "lean_io_baserecmutex_new",
   "lean_io_baserecmutex_try_lock",
   "lean_io_baserecmutex_unlock",
   "lean_io_basesharedmutex_new",
   "lean_io_basesharedmutex_read",
   "lean_io_basesharedmutex_try_read",
   "lean_io_basesharedmutex_try_write",
   "lean_io_basesharedmutex_unlock_read",
   "lean_io_basesharedmutex_unlock_write",
   "lean_io_basesharedmutex_write",
   "lean_io_condvar_new",
   "lean_io_condvar_notify_all",
   "lean_io_condvar_notify_one",
   "lean_io_condvar_wait",
   "lean_io_get_num_heartbeats",
   "lean_io_get_tid",
   "lean_io_result_show_error",
   "lean_max_small_nat",
   "lean_nat_extended_gcd",
   "lean_nat_size_in_bytes",
   "lean_nat_trailing_zeros",
   "lean_panic",
   "lean_sarray_ensure_capacity",
   "lean_slice_hash",
   "lean_string_utf8_get_bang",
   "lean_string_utf8_get_opt",
   "lean_utf8_n_strlen"]

@[expect script "{dir}", msg "^ok: RtProviders: "]
def main (_ : List String) : IO UInt32 := noC "RtProviders" do
  let lost := missing.filter (!pinned.contains ·)
  let gained := pinned.filter (!missing.contains ·)
  must (lost.isEmpty && gained.isEmpty)
    s!"RtTable's hplrt symbols without an hpl provider changed: newly missing {lost}, now provided {gained}; pinned is now:\n{missing}"
  return s!"{missing.length} of RtTable's hplrt symbols have no hpl provider, the pinned list"
