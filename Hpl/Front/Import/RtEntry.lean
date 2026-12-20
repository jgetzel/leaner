module

public import Lean.Data.Name
public import Hpl.Base.Target
public import Hpl.Base.RuntimeNames
import Gear.Dedup
open Gear (dedup)

public section

namespace Hpl.Rt

inductive Group
  | par | parDetach | task | alloc | span | copy | release | once | ref | console | handle | stdin | bn | room | obj | apply | perms
  | scalar
  deriving DecidableEq, Inhabited, Repr

inductive Impl
  | hplRt (decl : Lean.Name) (group : Group)
  | glue (group : Group)
  | cRuntime

inductive AllocFn | small | alloc | free | usable | detach | live
  deriving DecidableEq

def AllocFn.decl : AllocFn → Lean.Name
  | .small => `HplRt.Alloc.allocSmallIO
  | .alloc => `HplRt.Alloc.allocIO
  | .free => `HplRt.Alloc.freeIO
  | .usable => `HplRt.Alloc.usableIO
  | .detach => `HplRt.Alloc.detachIO
  | .live => `HplRt.Alloc.liveIO

def AllocFn.suffix : AllocFn → String
  | .small => "alloc_small"
  | .alloc => "alloc"
  | .free => "free"
  | .usable => "usable"
  | .detach => "detach"
  | .live => "live"

inductive OnceTy | obj | u8 | u16 | u32 | u64 | usize | f32 | f64
  deriving DecidableEq

def OnceTy.code : OnceTy → Nat
  | .obj => 0 | .u8 => 1 | .u16 => 2 | .u32 => 3 | .u64 => 4 | .usize => 5 | .f32 => 6 | .f64 => 7

def OnceTy.suffix : OnceTy → String
  | .obj => "obj" | .u8 => "uint8" | .u16 => "uint16" | .u32 => "uint32" | .u64 => "uint64" | .usize => "usize"
  | .f32 => "float32" | .f64 => "float"

inductive Row
  | parFork
  | parJoin
  | parWork
  | parRunJob
  | parDetach
  | parDrop
  | tkSpawn
  | tkPure
  | tkMap
  | tkBind
  | tkGet
  | tkCancel
  | tkCheckCanceled
  | tkState
  | tkWaitAny
  | tkPromiseNew
  | tkPromiseResolve
  | tkPromiseResult
  | tkRelease
  | tkPromiseRelease
  | tkFinalize
  | tkRunC
  | tkWeak
  | tkSpawnCore
  | tkPureLean
  | tkMapCore
  | tkBindCore
  | tkGetLean
  | ioCheckCanceledCore
  | ioCancelCore
  | ioGetTaskStateCore
  | ioWaitAnyCore
  | ioAsTask
  | ioMapTask
  | ioBindTask
  | ioCheckCanceled
  | ioCancel
  | ioGetTaskState
  | ioWait
  | ioWaitAny
  | ioPromiseNew
  | ioPromiseResolve
  | ioPromiseResultOpt
  | tkReleaseRt
  | tkPromiseReleaseRt
  | tkWaitRt
  | tkFinalizeRt
  | lamSmall
  | lamAlloc
  | lamFree
  | lamUsable
  | lamDetach
  | lamLive
  | laSmall
  | laAlloc
  | laFree
  | laUsable
  | laDetach
  | laLive
  | spanTake
  | spanGive
  | copyString
  | copyStringNl
  | copySArray
  | copySArrayNl
  | copyExpandArray
  | copyExpandArrayNl
  | arrayPush
  | byteArrayPush
  | byteArrayCopySlice
  | mkArray
  | sarrayEqCold
  | stringHash
  | byteArrayHash
  | stringToUtf8
  | stringFromUtf8
  | stringValidateUtf8
  | mkStringUnchecked
  | stringPushCold
  | stringUtf8Set
  | stringUtf8Get
  | stringEqCold
  | stringLt
  | stringCompare
  | byteArrayLt
  | byteArrayCompare
  | stringMemcmp
  | stringMemcmpLt
  | stringMemcmpCompare
  | stringUtf8Extract
  | stringAppend
  | mkStringFromBytes
  | mkStringFromBytesUnchecked
  | mkAsciiStringUnchecked
  | stringGetFastCold
  | stringNextFastCold
  | mkString
  | decRefCold
  | incRefHugeN
  | markPersistentFn
  | markMtFn
  | markPersistent
  | markMt
  | runtimeMarkMt
  | runtimeMarkPersistent
  | runtimeForget
  | objectByteSize
  | objectDataByteSize
  | registerExternalClass
  | onceObj
  | onceU8
  | onceU16
  | onceU32
  | onceU64
  | onceUsize
  | onceF32
  | onceF64
  | thunkGetCore
  | stMkRef
  | stRefGet
  | stRefTake
  | stRefPut
  | stRefSwap
  | stRefPtrEq
  | panicFn
  | panicFnBorrowed
  | setPanicMessages
  | arrayGetPanic
  | arraySetPanic
  | dbgTrace
  | dbgTraceIfShared
  | dbgSleep
  | optionGetOrBlock
  | getStdout
  | getStderr
  | getCurrentTime
  | setStdout
  | setStderr
  | exitFlush
  | hFinalize
  | hForeach
  | hClass
  | hFlushAll
  | getStdin
  | setStdin
  | bnAlloc
  | bnFinish
  | bnFinishInt
  | bnGet
  | bnSet
  | bnSetOwn
  | bnLimb
  | bnSize
  | bnIView
  | bnIsNeg
  | bnTooBig
  | strReserve
  | baReserve
  | faReserve
  | noRoom
  | baRoom
  | faRoom
  | strPushChar
  | strOfArray
  | utf8Count
  | allocSmallObjectCore
  | incHeartbeat
  | allocObject
  | freeObject
  | allocCtor
  | apply (entry : ApplyEntry)
  | revPrefix
  | internalPanic
  | internalPanicOutOfMemory
  | internalPanicUnreachable
  | internalPanicRcOverflow
  | internalPanicOverflow
  | notifyAssert
  | ioExit
  | ioForceExit
  | leanSorry
  | platformNbits
  | platformWindows
  | platformOsx
  | platformLinux
  | platformEmscripten
  | initializeThread
  | finalizeThread
  | floatOfBits
  | floatToBits
  | floatIsnan
  | floatIsinf
  | floatIsfinite
  | float32OfBits
  | float32ToBits
  | float32Isnan
  | float32Isinf
  | float32Isfinite
  deriving DecidableEq, Inhabited, Repr

structure Entry where
  impl : Impl
  cname : Option String := none
  leanSym : Option String := none
  uncheckedOf : Option Row := none
  key : Bool := false
  realRef : Bool := false
  platform : Option (Target.OS → Nat → Target.PlatformValue) := none

private def platformRow (sym : String) (f : Target.OS → Nat → Target.PlatformValue) : Entry :=
  { impl := .cRuntime, leanSym := some sym, platform := some f }

private def allocRow (lam : Bool) (f : AllocFn) : Entry :=
  { impl := .hplRt f.decl .alloc, cname := some ((if lam then "hpl_lam_" else "hpl_la_") ++ f.suffix), key := !lam && f == .small }

private def onceRow (t : OnceTy) : Entry :=
  { impl := .hplRt `HplRt.Once.coldIO .once, leanSym := some s!"lean_{t.suffix}_once_cold", key := t == .obj }

def Row.entry : Row → Entry
  | .parFork => { impl := .hplRt `HplRt.Par.fork .par, cname := some "hpl_fork" }
  | .parJoin => { impl := .hplRt `HplRt.Par.join .par, cname := some "hpl_join" }
  | .parWork => { impl := .hplRt `HplRt.Par.work .par, cname := some "hpl_thr_run_work", key := true }
  | .parRunJob => { impl := .hplRt `HplRt.Par.runJob .par, cname := some "hpl_thr_run_job" }
  | .parDetach => { impl := .hplRt `HplRt.Par.detach .parDetach, cname := some "hpl_detach", key := true }
  | .parDrop => { impl := .hplRt `HplRt.Par.drop .parDetach, cname := some "hpl_drop" }
  | .tkSpawn => { impl := .hplRt `HplRt.Task.spawn .task, cname := some "hpl_task_spawn" }
  | .tkPure => { impl := .hplRt `HplRt.Task.pureTask .task, cname := some "hpl_task_pure" }
  | .tkMap => { impl := .hplRt `HplRt.Task.map .task, cname := some "hpl_task_map" }
  | .tkBind => { impl := .hplRt `HplRt.Task.bind .task, cname := some "hpl_task_bind" }
  | .tkGet => { impl := .hplRt `HplRt.Task.get .task, cname := some "hpl_task_get" }
  | .tkCancel => { impl := .hplRt `HplRt.Task.cancel .task, cname := some "hpl_task_cancel" }
  | .tkCheckCanceled => { impl := .hplRt `HplRt.Task.checkCanceled .task, cname := some "hpl_task_check_canceled" }
  | .tkState => { impl := .hplRt `HplRt.Task.state .task, cname := some "hpl_task_state" }
  | .tkWaitAny => { impl := .hplRt `HplRt.Task.waitAny .task, cname := some "hpl_task_wait_any" }
  | .tkPromiseNew => { impl := .hplRt `HplRt.Task.promiseNew .task, cname := some "hpl_task_promise_new" }
  | .tkPromiseResolve => { impl := .hplRt `HplRt.Task.promiseResolve .task, cname := some "hpl_task_promise_resolve" }
  | .tkPromiseResult => { impl := .hplRt `HplRt.Task.promiseResult .task, cname := some "hpl_task_promise_result" }
  | .tkRelease => { impl := .hplRt `HplRt.Task.release .task, cname := some "hpl_task_release" }
  | .tkPromiseRelease => { impl := .hplRt `HplRt.Task.promiseRelease .task, cname := some "hpl_task_promise_release" }
  | .tkFinalize => { impl := .hplRt `HplRt.Task.finalize .task, cname := some "hpl_task_finalize" }
  | .tkRunC => { impl := .hplRt `HplRt.Task.run .task, cname := some "hpl_tk_run_c", key := true }
  | .tkWeak => { impl := .glue .task }
  | .tkSpawnCore => { impl := .glue .task, leanSym := some "lean_task_spawn_core" }
  | .tkPureLean => { impl := .glue .task, leanSym := some "lean_task_pure" }
  | .tkMapCore => { impl := .glue .task, leanSym := some "lean_task_map_core" }
  | .tkBindCore => { impl := .glue .task, leanSym := some "lean_task_bind_core" }
  | .tkGetLean => { impl := .glue .task, leanSym := some "lean_task_get" }
  | .ioCheckCanceledCore => { impl := .glue .task, leanSym := some "lean_io_check_canceled_core" }
  | .ioCancelCore => { impl := .glue .task, leanSym := some "lean_io_cancel_core" }
  | .ioGetTaskStateCore => { impl := .glue .task, leanSym := some "lean_io_get_task_state_core" }
  | .ioWaitAnyCore => { impl := .glue .task, leanSym := some "lean_io_wait_any_core" }
  | .ioAsTask => { impl := .glue .task, leanSym := some "lean_io_as_task" }
  | .ioMapTask => { impl := .glue .task, leanSym := some "lean_io_map_task" }
  | .ioBindTask => { impl := .glue .task, leanSym := some "lean_io_bind_task" }
  | .ioCheckCanceled => { impl := .glue .task, leanSym := some "lean_io_check_canceled" }
  | .ioCancel => { impl := .glue .task, leanSym := some "lean_io_cancel" }
  | .ioGetTaskState => { impl := .glue .task, leanSym := some "lean_io_get_task_state" }
  | .ioWait => { impl := .glue .task, leanSym := some "lean_io_wait" }
  | .ioWaitAny => { impl := .glue .task, leanSym := some "lean_io_wait_any" }
  | .ioPromiseNew => { impl := .glue .task, leanSym := some "lean_io_promise_new" }
  | .ioPromiseResolve => { impl := .glue .task, leanSym := some "lean_io_promise_resolve" }
  | .ioPromiseResultOpt => { impl := .glue .task, leanSym := some "lean_io_promise_result_opt" }
  | .tkReleaseRt => { impl := .glue .task, cname := some "hpl_rt_task_release" }
  | .tkPromiseReleaseRt => { impl := .glue .task, cname := some "hpl_rt_promise_release" }
  | .tkWaitRt => { impl := .glue .task, cname := some "hpl_rt_task_wait" }
  | .tkFinalizeRt => { impl := .glue .task, cname := some "hpl_rt_task_finalize" }
  | .lamSmall => allocRow true .small
  | .lamAlloc => allocRow true .alloc
  | .lamFree => allocRow true .free
  | .lamUsable => allocRow true .usable
  | .lamDetach => allocRow true .detach
  | .lamLive => allocRow true .live
  | .laSmall => allocRow false .small
  | .laAlloc => allocRow false .alloc
  | .laFree => allocRow false .free
  | .laUsable => allocRow false .usable
  | .laDetach => allocRow false .detach
  | .laLive => allocRow false .live
  | .spanTake => { impl := .hplRt `HplRt.Span.takeIO .span, cname := some "hpl_span_take", key := true }
  | .spanGive => { impl := .hplRt `HplRt.Span.giveIO .span, cname := some "hpl_span_give" }
  | .copyString => { impl := .hplRt `HplRt.Copy.copyStringIO .copy, leanSym := some "lean_copy_string" }
  | .copyStringNl => { impl := .hplRt `HplRt.Copy.copyStringNl .copy, leanSym := some "lean_copy_string_nonlinear" }
  | .copySArray => { impl := .hplRt `HplRt.Copy.copySArrayIO .copy, leanSym := some "lean_copy_sarray" }
  | .copySArrayNl => { impl := .hplRt `HplRt.Copy.copySArrayNl .copy, leanSym := some "lean_copy_sarray_nonlinear" }
  | .copyExpandArray => { impl := .hplRt `HplRt.Copy.copyExpandArrayIO .copy, leanSym := some "lean_copy_expand_array" }
  | .copyExpandArrayNl => { impl := .hplRt `HplRt.Copy.copyExpandArrayNl .copy, leanSym := some "lean_copy_expand_array_nonlinear" }
  | .arrayPush => { impl := .hplRt `HplRt.Copy.arrayPushIO .copy, leanSym := some "lean_array_push", key := true }
  | .byteArrayPush => { impl := .hplRt `HplRt.Copy.byteArrayPush .copy, leanSym := some "lean_byte_array_push" }
  | .byteArrayCopySlice => { impl := .hplRt `HplRt.Copy.byteArrayCopySlice .copy, leanSym := some "lean_byte_array_copy_slice" }
  | .mkArray => { impl := .hplRt `HplRt.Array.replicate .copy, leanSym := some "lean_mk_array" }
  | .sarrayEqCold => { impl := .hplRt `HplRt.Copy.sarrayEqColdIO .copy, leanSym := some "lean_sarray_eq_cold" }
  | .stringHash => { impl := .hplRt `HplRt.Hash.string .copy, leanSym := some "lean_string_hash" }
  | .byteArrayHash => { impl := .hplRt `HplRt.Hash.byteArray .copy, leanSym := some "lean_byte_array_hash" }
  | .stringToUtf8 => { impl := .hplRt `HplRt.Copy.toUtf8 .copy, leanSym := some "lean_string_to_utf8" }
  | .stringFromUtf8 => { impl := .hplRt `HplRt.Copy.fromUtf8 .copy, leanSym := some "lean_string_from_utf8_unchecked" }
  | .stringValidateUtf8 => { impl := .hplRt `HplRt.Copy.validateUtf8 .copy, leanSym := some "lean_string_validate_utf8" }
  | .mkStringUnchecked => { impl := .hplRt `HplRt.Copy.mkStringUnchecked .copy, leanSym := some "lean_mk_string_unchecked" }
  | .stringPushCold => { impl := .hplRt `HplRt.Copy.pushCold .copy, leanSym := some "lean_string_push_cold" }
  | .stringUtf8Set => { impl := .hplRt `HplRt.Copy.stringUtf8Set .copy, leanSym := some "lean_string_utf8_set" }
  | .stringUtf8Get => { impl := .hplRt `HplRt.Copy.utf8Get .copy, leanSym := some "lean_string_utf8_get" }
  | .stringEqCold => { impl := .hplRt `HplRt.Copy.stringEqCold .copy, leanSym := some "lean_string_eq_cold" }
  | .stringLt => { impl := .hplRt `HplRt.Copy.stringLt .copy, leanSym := some "lean_string_lt" }
  | .stringCompare => { impl := .hplRt `HplRt.Copy.stringCompare .copy, leanSym := some "lean_string_compare" }
  | .byteArrayLt => { impl := .hplRt `HplRt.Copy.byteArrayLt .copy, leanSym := some "lean_byte_array_lt" }
  | .byteArrayCompare => { impl := .hplRt `HplRt.Copy.byteArrayCompare .copy, leanSym := some "lean_byte_array_compare" }
  | .stringMemcmp => { impl := .hplRt `HplRt.Copy.stringMemcmp .copy, leanSym := some "lean_string_memcmp" }
  | .stringMemcmpLt => { impl := .hplRt `HplRt.Copy.stringMemcmpLt .copy, leanSym := some "lean_string_memcmp_lt" }
  | .stringMemcmpCompare => { impl := .hplRt `HplRt.Copy.stringMemcmpCompare .copy, leanSym := some "lean_string_memcmp_compare" }
  | .stringUtf8Extract => { impl := .hplRt `HplRt.String.extractRaw .copy, leanSym := some "lean_string_utf8_extract" }
  | .stringAppend => { impl := .hplRt `HplRt.String.append .copy, leanSym := some "lean_string_append" }
  | .mkStringFromBytes => { impl := .hplRt `HplRt.Copy.mkStringFromBytes .copy, leanSym := some "lean_mk_string_from_bytes" }
  | .mkStringFromBytesUnchecked => { impl := .hplRt `HplRt.Copy.mkStringFromBytesUnchecked .copy, leanSym := some "lean_mk_string_from_bytes_unchecked" }
  | .mkAsciiStringUnchecked => { impl := .hplRt `HplRt.Copy.mkAsciiStringUnchecked .copy, leanSym := some "lean_mk_ascii_string_unchecked" }
  | .stringGetFastCold => { impl := .hplRt `HplRt.Copy.getFastCold .copy, leanSym := some "lean_string_utf8_get_fast_cold" }
  | .stringNextFastCold => { impl := .hplRt `HplRt.String.nextFastCold .copy, leanSym := some "lean_string_utf8_next_fast_cold" }
  | .mkString => { impl := .hplRt `HplRt.Copy.mkStringIO .copy, leanSym := some "lean_mk_string" }
  | .decRefCold => { impl := .hplRt `HplRt.Release.decRefColdIO .release, leanSym := some "lean_dec_ref_cold", key := true }
  | .incRefHugeN => { impl := .hplRt `HplRt.Release.incRefHugeNIO .release, leanSym := some "lean_inc_ref_huge_n" }
  | .markPersistentFn => { impl := .glue .release, cname := some "hpl_rt_mark_persistent_fn" }
  | .markMtFn => { impl := .glue .release, cname := some "hpl_rt_mark_mt_fn" }
  | .markPersistent => { impl := .hplRt `HplRt.Release.markPersistentIO .release, leanSym := some "lean_mark_persistent" }
  | .markMt => { impl := .hplRt `HplRt.Release.markMtIO .release, leanSym := some "lean_mark_mt" }
  | .runtimeMarkMt => { impl := .glue .release, leanSym := some "lean_runtime_mark_multi_threaded" }
  | .runtimeMarkPersistent => { impl := .glue .release, leanSym := some "lean_runtime_mark_persistent" }
  | .runtimeForget => { impl := .hplRt `HplRt.Release.forgetIO .release, leanSym := some "lean_runtime_forget" }
  | .objectByteSize => { impl := .hplRt `HplRt.Release.objectByteSizeIO .release, leanSym := some "lean_object_byte_size" }
  | .objectDataByteSize => { impl := .hplRt `HplRt.Release.objectDataByteSizeIO .release, leanSym := some "lean_object_data_byte_size" }
  | .registerExternalClass => { impl := .hplRt `HplRt.Release.registerExternalClassIO .release, leanSym := some "lean_register_external_class" }
  | .onceObj => onceRow .obj
  | .onceU8 => onceRow .u8
  | .onceU16 => onceRow .u16
  | .onceU32 => onceRow .u32
  | .onceU64 => onceRow .u64
  | .onceUsize => onceRow .usize
  | .onceF32 => onceRow .f32
  | .onceF64 => onceRow .f64
  | .thunkGetCore => { impl := .hplRt `HplRt.Ref.thunkGetCoreIO .ref, leanSym := some "lean_thunk_get_core" }
  | .stMkRef => { impl := .hplRt `HplRt.Ref.mkRefIO .ref, leanSym := some "lean_st_mk_ref" }
  | .stRefGet => { impl := .hplRt `HplRt.Ref.getIO .ref, leanSym := some "lean_st_ref_get", key := true }
  | .stRefTake => { impl := .hplRt `HplRt.Ref.takeIO .ref, leanSym := some "lean_st_ref_take" }
  | .stRefPut => { impl := .hplRt `HplRt.Ref.putIO .ref, leanSym := some "lean_st_ref_put" }
  | .stRefSwap => { impl := .hplRt `HplRt.Ref.swapIO .ref, leanSym := some "lean_st_ref_swap" }
  | .stRefPtrEq => { impl := .hplRt `HplRt.Ref.sameRefIO .ref, leanSym := some "lean_st_ref_ptr_eq" }
  | .panicFn => { impl := .hplRt `HplRt.Console.panicFnIO .console, leanSym := some "lean_panic_fn" }
  | .panicFnBorrowed => { impl := .hplRt `HplRt.Console.panicFnBorrowedIO .console, leanSym := some "lean_panic_fn_borrowed" }
  | .setPanicMessages => { impl := .hplRt `HplRt.Console.setPanicMessagesIO .console, leanSym := some "lean_set_panic_messages" }
  | .arrayGetPanic => { impl := .hplRt `HplRt.Console.arrayGetPanicIO .console, leanSym := some "lean_array_get_panic" }
  | .arraySetPanic => { impl := .hplRt `HplRt.Console.arraySetPanicIO .console, leanSym := some "lean_array_set_panic" }
  | .dbgTrace => { impl := .hplRt `HplRt.Console.dbgTraceIO .console, leanSym := some "lean_dbg_trace" }
  | .dbgTraceIfShared => { impl := .hplRt `HplRt.Console.dbgTraceIfSharedIO .console, leanSym := some "lean_dbg_trace_if_shared" }
  | .dbgSleep => { impl := .hplRt `HplRt.Console.dbgSleepIO .console, leanSym := some "lean_dbg_sleep" }
  | .optionGetOrBlock => { impl := .hplRt `HplRt.Console.optionGetOrBlockIO .console, leanSym := some "lean_option_get_or_block" }
  | .getStdout => { impl := .hplRt `HplRt.Console.getStdoutIO .console, leanSym := some "lean_get_stdout" }
  | .getStderr => { impl := .hplRt `HplRt.Console.getStderrIO .console, leanSym := some "lean_get_stderr" }
  | .getCurrentTime => { impl := .hplRt `HplRt.IO.getCurrentTime .console, leanSym := some "lean_get_current_time" }
  | .setStdout => { impl := .hplRt `HplRt.Console.setStdoutIO .console, leanSym := some "lean_get_set_stdout" }
  | .setStderr => { impl := .hplRt `HplRt.Console.setStderrIO .console, leanSym := some "lean_get_set_stderr" }
  | .exitFlush => { impl := .hplRt `HplRt.Console.exitFlushIO .console, cname := some "hpl_rt_exit_flush", key := true }
  | .hFinalize => { impl := .hplRt `HplRt.IO.finalizeIO .handle, cname := some "hpl_rt_h_finalize", key := true }
  | .hForeach => { impl := .glue .handle, cname := some "hpl_rt_h_foreach" }
  | .hClass => { impl := .glue .handle, cname := some "hpl_rt_h_class" }
  | .hFlushAll => { impl := .hplRt `HplRt.IO.flushAllIO .handle, cname := some "hpl_rt_h_flush_all" }
  | .getStdin => { impl := .hplRt `HplRt.IO.getStdinIO .stdin, leanSym := some "lean_get_stdin", key := true }
  | .setStdin => { impl := .hplRt `HplRt.IO.setStdinIO .stdin, leanSym := some "lean_get_set_stdin" }
  | .bnAlloc => { impl := .hplRt `HplRt.BnObj.allocIO .bn, cname := some "hpl_rt_bn_alloc" }
  | .bnFinish => { impl := .hplRt `HplRt.BnObj.finishIO .bn, cname := some "hpl_rt_bn_finish", key := true }
  | .bnFinishInt => { impl := .hplRt `HplRt.BnObj.finishIntIO .bn, cname := some "hpl_rt_bn_finish_int" }
  | .bnGet => { impl := .hplRt `HplRt.BnObj.getIO .bn, cname := some "hpl_rt_bn_get" }
  | .bnSet => { impl := .hplRt `HplRt.BnObj.setIO .bn, cname := some "hpl_rt_bn_set" }
  | .bnSetOwn => { impl := .hplRt `HplRt.BnObj.setOwnIO .bn, uncheckedOf := some .bnSet }
  | .bnLimb => { impl := .hplRt `HplRt.BnObj.limbIO .bn, cname := some "hpl_rt_bn_limb" }
  | .bnSize => { impl := .hplRt `HplRt.BnObj.sizeIO .bn, cname := some "hpl_rt_bn_size" }
  | .bnIView => { impl := .hplRt `HplRt.BnObj.ofIntIO .bn, cname := some "hpl_rt_bn_iview" }
  | .bnIsNeg => { impl := .hplRt `HplRt.BnObj.isNegIO .bn, cname := some "hpl_rt_bn_isneg" }
  | .bnTooBig => { impl := .hplRt `HplRt.BnObj.tooBigIO .bn, cname := some "hpl_rt_bn_too_big" }
  | .strReserve => { impl := .hplRt `HplRt.Room.strReserveIO .room, cname := some "hpl_rt_str_reserve", key := true }
  | .baReserve => { impl := .hplRt `HplRt.Room.baReserveIO .room, cname := some "hpl_rt_ba_reserve" }
  | .faReserve => { impl := .hplRt `HplRt.Room.faReserveIO .room, cname := some "hpl_rt_fa_reserve" }
  | .noRoom => { impl := .glue .room, cname := some "hpl_rt_no_room" }
  | .baRoom => { impl := .hplRt `HplRt.Room.baGrowIO .room, cname := some "hpl_rt_ba_room" }
  | .faRoom => { impl := .hplRt `HplRt.Room.faGrowIO .room, cname := some "hpl_rt_fa_room" }
  | .strPushChar => { impl := .hplRt `HplRt.Room.strPushCharIO .room, cname := some "hpl_rt_str_push_char" }
  | .strOfArray => { impl := .hplRt `HplRt.Room.strOfArrayIO .room, cname := some "hpl_string_of_array" }
  | .utf8Count => { impl := .hplRt `HplRt.Room.utf8CountIO .room, cname := some "hpl_utf8_count" }
  | .allocSmallObjectCore => { impl := .hplRt `HplRt.Obj.allocSmallCoreIO .obj, cname := some "lean_alloc_small_object_core" }
  | .incHeartbeat => { impl := .hplRt `HplRt.Obj.incHeartbeatIO .obj, leanSym := some "lean_inc_heartbeat" }
  | .allocObject => { impl := .hplRt `HplRt.Obj.allocObjectIO .obj, leanSym := some "lean_alloc_object" }
  | .freeObject => { impl := .hplRt `HplRt.Obj.freeObjectIO .obj, leanSym := some "lean_free_object", realRef := true }
  | .allocCtor => { impl := .hplRt `HplRt.Obj.allocCtorIO .obj, cname := some "hpl_rt_alloc_ctor", key := true }
  | .apply entry => { impl := .hplRt `HplRt.Apply.applyIO .apply, leanSym := some entry.leanSym, key := entry matches .n }
  | .revPrefix => { impl := .hplRt `HplRt.Array.revPrefix .perms, key := true }
  | .internalPanic => { impl := .cRuntime, leanSym := some "lean_internal_panic" }
  | .internalPanicOutOfMemory => { impl := .cRuntime, leanSym := some "lean_internal_panic_out_of_memory" }
  | .internalPanicUnreachable => { impl := .cRuntime, leanSym := some "lean_internal_panic_unreachable" }
  | .internalPanicRcOverflow => { impl := .cRuntime, leanSym := some "lean_internal_panic_rc_overflow" }
  | .internalPanicOverflow => { impl := .cRuntime, leanSym := some "lean_internal_panic_overflow" }
  | .notifyAssert => { impl := .cRuntime, leanSym := some "lean_notify_assert" }
  | .ioExit => { impl := .cRuntime, leanSym := some "lean_io_exit" }
  | .ioForceExit => { impl := .cRuntime, leanSym := some "lean_io_force_exit" }
  | .leanSorry => { impl := .cRuntime, leanSym := some "lean_sorry" }
  | .platformNbits => platformRow "lean_system_platform_nbits" fun _ bits => .nat bits
  | .platformWindows => platformRow "lean_system_platform_windows" fun os _ => .flag (os == .windows)
  | .platformOsx => platformRow "lean_system_platform_osx" fun os _ => .flag (os == .osx)
  | .platformLinux => platformRow "lean_system_platform_linux" fun os _ => .flag (os == .linux)
  | .platformEmscripten => platformRow "lean_system_platform_emscripten" fun os _ => .flag (os == .emscripten)
  | .initializeThread => { impl := .cRuntime, leanSym := some "lean_initialize_thread" }
  | .finalizeThread => { impl := .cRuntime, leanSym := some "lean_finalize_thread" }
  | .floatOfBits => { impl := .glue .scalar, leanSym := some "lean_float_of_bits" }
  | .floatToBits => { impl := .glue .scalar, leanSym := some "lean_float_to_bits" }
  | .floatIsnan => { impl := .glue .scalar, leanSym := some "lean_float_isnan" }
  | .floatIsinf => { impl := .glue .scalar, leanSym := some "lean_float_isinf" }
  | .floatIsfinite => { impl := .glue .scalar, leanSym := some "lean_float_isfinite" }
  | .float32OfBits => { impl := .glue .scalar, leanSym := some "lean_float32_of_bits" }
  | .float32ToBits => { impl := .glue .scalar, leanSym := some "lean_float32_to_bits" }
  | .float32Isnan => { impl := .glue .scalar, leanSym := some "lean_float32_isnan" }
  | .float32Isinf => { impl := .glue .scalar, leanSym := some "lean_float32_isinf" }
  | .float32Isfinite => { impl := .glue .scalar, leanSym := some "lean_float32_isfinite" }

def order : List Row :=
  [.parFork, .parJoin, .parWork, .parRunJob, .parDetach, .parDrop, .tkSpawn, .tkPure, .tkMap, .tkBind, .tkGet, 
   .tkCancel, .tkCheckCanceled, .tkState, .tkWaitAny, .tkPromiseNew, .tkPromiseResolve, .tkPromiseResult, 
   .tkRelease, .tkPromiseRelease, .tkFinalize, .tkRunC, .tkWeak, .tkSpawnCore, .tkPureLean, .tkMapCore, 
   .tkBindCore, .tkGetLean, .ioCheckCanceledCore, .ioCancelCore, .ioGetTaskStateCore, .ioWaitAnyCore, .ioAsTask, 
   .ioMapTask, .ioBindTask, .ioCheckCanceled, .ioCancel, .ioGetTaskState, .ioWait, .ioWaitAny, .ioPromiseNew, 
   .ioPromiseResolve, .ioPromiseResultOpt, .tkReleaseRt, .tkPromiseReleaseRt, .tkWaitRt, .tkFinalizeRt, .lamSmall, 
   .lamAlloc, .lamFree, .lamUsable, .lamDetach, .lamLive, .laSmall, .laAlloc, .laFree, .laUsable, .laDetach, 
   .laLive, .spanTake, .spanGive, .copyString, .copyStringNl, .copySArray, .copySArrayNl, .copyExpandArray, 
   .copyExpandArrayNl, .arrayPush, .byteArrayPush, .byteArrayCopySlice, .mkArray, .sarrayEqCold, .stringHash, .byteArrayHash, .stringToUtf8, .stringFromUtf8, .stringValidateUtf8, .mkStringUnchecked, .stringPushCold, .stringUtf8Set, .stringUtf8Get, .stringEqCold, .stringLt, .stringCompare, .byteArrayLt, .byteArrayCompare, .stringMemcmp, .stringMemcmpLt, .stringMemcmpCompare, .stringUtf8Extract, .stringAppend, .mkStringFromBytes, .mkStringFromBytesUnchecked, .mkAsciiStringUnchecked, .stringGetFastCold, .stringNextFastCold, .mkString, .decRefCold, .incRefHugeN, .markPersistentFn, .markMtFn,
   .markPersistent, .markMt, .runtimeMarkMt, .runtimeMarkPersistent, .runtimeForget, .objectByteSize, 
   .objectDataByteSize, .registerExternalClass, .onceObj, .onceU8, .onceU16, .onceU32, .onceU64, .onceUsize, 
   .onceF32, .onceF64, .thunkGetCore, .stMkRef, .stRefGet, .stRefTake, .stRefPut, .stRefSwap, .stRefPtrEq, 
   .panicFn, .panicFnBorrowed, .setPanicMessages, .arrayGetPanic, .arraySetPanic, .dbgTrace, .dbgTraceIfShared, 
   .dbgSleep, .optionGetOrBlock, .getStdout, .getStderr, .getCurrentTime, .setStdout, .setStderr, .exitFlush, .hFinalize,
   .hForeach, .hClass, .hFlushAll, .getStdin, .setStdin, .bnAlloc, .bnFinish, .bnFinishInt, .bnGet, .bnSet, 
   .bnSetOwn, .bnLimb, .bnSize, .bnIView, .bnIsNeg, .bnTooBig, .strReserve, .baReserve, .faReserve, .noRoom, 
   .baRoom, .faRoom, .strPushChar, .strOfArray, .utf8Count, .allocSmallObjectCore, .incHeartbeat, .allocObject, .freeObject, .allocCtor, .apply .n, .apply .m] ++
  (List.range maxClosureArgs).map (fun i => .apply (.fixed (i + 1))) ++
  [.revPrefix, .internalPanic, .internalPanicOutOfMemory,
   .internalPanicUnreachable, .internalPanicRcOverflow, .internalPanicOverflow, .notifyAssert, .ioExit, 
   .ioForceExit, .leanSorry, .platformNbits, .platformWindows, .platformOsx, .platformLinux, .platformEmscripten, 
   .initializeThread, .finalizeThread, .floatOfBits, .floatToBits, .floatIsnan, .floatIsinf, .floatIsfinite, 
   .float32OfBits, .float32ToBits, .float32Isnan, .float32Isinf, .float32Isfinite]

private def platformRows : List (String × (Target.OS → Nat → Target.PlatformValue)) :=
  order.filterMap fun row => do
    let e := row.entry
    return (← e.leanSym, ← e.platform)

def _root_.Hpl.Target.OS.platformTests (os : Target.OS) (bits : Nat) : List (String × Target.PlatformValue) :=
  platformRows.map fun (sym, value) => (sym, value os bits)

def _root_.Hpl.Target.Target.platformTests (t : Target.Target) : List (String × Target.PlatformValue) :=
  t.os.platformTests t.bits

def Entry.base (e : Entry) : Option String :=
  e.cname <|> e.leanSym.map fun s => "hpl_rt_" ++ (s.drop 5).toString

def Row.name (r : Row) : String :=
  let e := r.entry
  (e.base <|> e.uncheckedOf.bind fun u => u.entry.base.map (fun base => uncheckedName base)).getD ""

def Row.group? (r : Row) : Option Group := match r.entry.impl with
  | .hplRt _ g | .glue g => some g
  | .cRuntime => none

def Row.decl? (r : Row) : Option Lean.Name := match r.entry.impl with
  | .hplRt d _ => some d
  | _ => none

def Group.rows (g : Group) : List Row := order.filter (·.group? == some g)

def Group.decls (g : Group) : List Lean.Name := dedup (g.rows.filterMap (·.decl?))

def Group.key (g : Group) : Lean.Name :=
  (g.rows.findSome? fun r => if r.entry.key then r.decl? else none).getD .anonymous

def Group.ns (g : Group) : Lean.Name := g.key.getPrefix

def Group.leanSyms (g : Group) : List String := g.rows.filterMap (·.entry.leanSym)

def Group.missing (gs : List Group) (has : Lean.Name → Bool) : Option Group :=
  gs.find? fun g => !g.decls.all has

def orList : List String → String
  | [] => ""
  | [x] => x
  | xs => ", ".intercalate xs.dropLast ++ " or " ++ xs.getLast!

inductive Place | item | keyed | obj
  deriving DecidableEq

structure Block where
  groups : List Group
  place : Place

def blocks : List Block :=
  [⟨[.par, .parDetach], .item⟩, ⟨[.task], .item⟩, ⟨[.alloc], .keyed⟩, ⟨[.span], .keyed⟩, ⟨[.copy], .keyed⟩, ⟨[.release], .keyed⟩,
   ⟨[.once], .keyed⟩, ⟨[.ref], .keyed⟩, ⟨[.console], .keyed⟩, ⟨[.handle], .keyed⟩, ⟨[.stdin], .keyed⟩, ⟨[.bn], .item⟩, ⟨[.room], .item⟩,
   ⟨[.obj, .apply], .obj⟩]

def Block.key (b : Block) : Lean.Name := (b.groups.head?.map Group.key).getD .anonymous

def abiRoots : List Lean.Name := dedup ((blocks.flatMap (·.groups)).flatMap Group.decls)

def objRoots : List Lean.Name := (blocks.filter (·.place == Place.obj)).flatMap fun b => b.groups.flatMap Group.decls

end Hpl.Rt
