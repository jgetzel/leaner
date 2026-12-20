module

public import Hpl.Front.Import.RtEntry
public import Hpl.Back.C

public section

namespace Hpl.RtGlue

open Hpl.Rt

inductive CTy
  | void | obj | objArg | objRes | bobjArg | bobjRes | size | u8 | u16 | u32 | u64 | unsigned | bool | float | double
  | charConst | extClass | finalizeProc | foreachProc | onceCell
  | ptr (t : CTy)
  | fn0 (ret : CTy)
  deriving DecidableEq, Inhabited

def CTy.c : CTy → C.Ty
  | .void => .void | .obj => .obj | .objArg => .named "lean_obj_arg" | .objRes => .named "lean_obj_res"
  | .bobjArg => .named "b_lean_obj_arg" | .bobjRes => .named "b_lean_obj_res"
  | .size => .size | .u8 => .u8 | .u16 => .u16 | .u32 => .u32 | .u64 => .u64 | .unsigned => .uint | .bool => .bool
  | .float => .f32 | .double => .f64 | .charConst => .const .char | .extClass => .named "lean_external_class"
  | .finalizeProc => .named "lean_external_finalize_proc" | .foreachProc => .named "lean_external_foreach_proc"
  | .onceCell => .named "lean_once_cell_t"
  | .ptr t => .ptr t.c
  | .fn0 r => .fnPtr r.c [.void]

structure Param where
  ty : CTy
  name : String

inductive When | present | unsplit | absent
  deriving DecidableEq

inductive Body
  | fwd
  | unit
  | stmts (locals : List (C.Ty × String)) (body : String → List C.Stmt)

inductive Shape
  | fn (link : C.Link) (ret : CTy) (params : List Param) (body : Body)
  | proto (link : C.Link) (ret : CTy) (params : List CTy)
  | var (link : C.Link) (ty : CTy) (init : C.Expr)
  | define (m : C.Attr) (attrs : List C.Attr)

structure Face where
  shape : Shape
  ifdef : Option C.LinkCond := none
  when : When := .present
  lean : Bool := false

private def n (r : Row) : String := r.name

private def lk (scope : C.Scope := .plain) (inl : C.Inl := .plain) (attrs : List C.Attr := []) : C.Link := { scope, inl, attrs }

private def call (f : String) (as : List C.Expr) : C.Expr := .call (.var f) as

private def lit (k : Nat) : C.Expr := .lit (.dec k)

private def szc (e : C.Expr) : C.Expr := .cast .size e

private def fn (link : C.Link) (ret : CTy) (params : List Param) (body : Body := .fwd)
    (ifdef : Option C.LinkCond := none) (when : When := .present) (lean : Bool := false) : Face :=
  { shape := .fn link ret params body, ifdef, when, lean }

private def markCap : Nat := 64

private def markBody (r : Row) : Body :=
  .stmts [(.arrN .size (.num (3 + markCap)), "t")] fun e => [.expr (.cast .void (call e [szc (.var "o"), szc (.var "t"), lit markCap, szc (.addr (.var (n r)))]))]

private def bitsBody (t : C.Ty) (x src fl : String) (nan : C.Expr) : Body :=
  .stmts [(t, x)] fun _ => [.expr (call "__builtin_memcpy" [.addr (.var x), .addr (.var src), .sizeof x]), .ret (.cond (call "__builtin_isnan" [.var fl]) nan (.var x))]

private def allocFace (lam : Bool) (f : AllocFn) : List Face :=
  let (ret, ps) : CTy × List Param := match f with
    | .small => (.size, [⟨.size, "sz"⟩])
    | .alloc => (.size, [⟨.size, "n"⟩])
    | .free => (.u8, [⟨.size, "p"⟩])
    | .usable => (.size, [⟨.size, "p"⟩])
    | .detach => (.u8, [])
    | .live => (.size, [])
  let link : C.Link := if !lam then lk else match f with
    | .small | .free => lk .static .always
    | .live => lk .static
    | _ => lk .static .hint
  [fn link ret ps (ifdef := some .allocHpl) (when := if lam then .unsplit else .present)]

private def onceFace (t : OnceTy) : List Face :=
  let ty : CTy := match t with
    | .obj => .obj | .u8 => .u8 | .u16 => .u16 | .u32 => .u32 | .u64 => .u64 | .usize => .size | .f32 => .float | .f64 => .double
  [fn (lk .plain .plain [.noinline]) ty [⟨.ptr ty, "loc"⟩, ⟨.ptr .onceCell, "tok"⟩, ⟨.fn0 ty, "init"⟩]
    (.stmts [] fun e => [.expr (.cast .void (call e [lit t.code, szc (.var "loc"), szc (.var "tok"), szc (.var "init")])), .ret (.deref (.var "loc"))])]

private def closureArgs : C.Ty × String := (.arrN .obj .closureMaxArgs, "b")

private def applyArr : List Face :=
  [fn (lk .plain .plain [.weak, .noinline]) .obj [⟨.obj, "f"⟩, ⟨.unsigned, "n"⟩, ⟨.ptr .obj, "as"⟩]
    (.stmts [closureArgs] fun e => [.ret (.cast .obj (call e [szc (.var "f"), .var "n", szc (.var "as"), szc (.var "b")]))])
    (ifdef := some .rtApply)]

private def applyK (k : Nat) : List Face :=
  let xs := (List.range k).map (s!"a{· + 1}")
  [fn (lk .plain .plain [.weak, .noinline]) .obj (⟨.obj, "f"⟩ :: xs.map (⟨.obj, ·⟩))
    (.stmts [closureArgs] fun e => [.decl (.arrN .obj k) "as" (.braces (xs.map .var)), .ret (.cast .obj (call e [szc (.var "f"), lit k, szc (.var "as"), szc (.var "b")]))])
    (ifdef := some .rtApply)]

def faces : Row → List Face
  | .parFork => [fn (lk .static .hint) .void [⟨.size, "j"⟩]]
  | .parJoin => [fn (lk .static .hint) .void [⟨.size, "j"⟩]]
  | .parWork => [fn (lk .static) .void []]
  | .parRunJob => [fn (lk .static) .void [⟨.size, "j"⟩]]
  | .parDetach => [fn (lk .static .hint) .void [⟨.size, "j"⟩, ⟨.u8, "dedicated"⟩]]
  | .parDrop => [fn (lk .static .hint) .size [⟨.size, "j"⟩]]
  | .tkSpawn => [fn (lk .static .hint) .obj [⟨.obj, "c"⟩, ⟨.unsigned, "prio"⟩, ⟨.u8, "keep"⟩]]
  | .tkPure => [fn (lk .static .hint) .obj [⟨.obj, "a"⟩]]
  | .tkMap => [fn (lk .static .hint) .obj [⟨.obj, "f"⟩, ⟨.obj, "t"⟩, ⟨.unsigned, "prio"⟩, ⟨.u8, "sync"⟩, ⟨.u8, "keep"⟩, ⟨.u8, "io"⟩]]
  | .tkBind => [fn (lk .static .hint) .obj [⟨.obj, "x"⟩, ⟨.obj, "f"⟩, ⟨.unsigned, "prio"⟩, ⟨.u8, "sync"⟩, ⟨.u8, "keep"⟩, ⟨.u8, "io"⟩]]
  | .tkGet => [fn (lk .static .hint) .obj [⟨.obj, "t"⟩]]
  | .tkCancel => [fn (lk .static .hint) .void [⟨.obj, "t"⟩]]
  | .tkCheckCanceled => [fn (lk .static .hint) .u8 []]
  | .tkState => [fn (lk .static .hint) .u8 [⟨.obj, "t"⟩]]
  | .tkWaitAny => [fn (lk .static .hint) .obj [⟨.obj, "l"⟩]]
  | .tkPromiseNew => [fn (lk .static .hint) .obj []]
  | .tkPromiseResolve => [fn (lk .static .hint) .void [⟨.obj, "v"⟩, ⟨.obj, "p"⟩]]
  | .tkPromiseResult => [fn (lk .static .hint) .obj [⟨.obj, "p"⟩]]
  | .tkRelease => [fn (lk .static .hint) .void [⟨.obj, "t"⟩]]
  | .tkPromiseRelease => [fn (lk .static .hint) .void [⟨.obj, "p"⟩]]
  | .tkFinalize => [fn (lk .static .hint) .void []]
  | .tkRunC => [fn (lk .static) .void [⟨.size, "j"⟩]]
  | .tkWeak => [{ shape := .define .tkWeak [.weak], ifdef := some .rtStart }]
  | .tkSpawnCore => [fn (lk .plain .plain [.tkWeak]) .obj [⟨.obj, "c"⟩, ⟨.unsigned, "prio"⟩, ⟨.bool, "keep"⟩] (.stmts [] fun _ => [.ret (call (n .tkSpawn) [(.var "c"), (.var "prio"), (.var "keep")])]) (ifdef := some .rtStart) (lean := true)]
  | .tkPureLean => [fn (lk .plain .plain [.tkWeak]) .obj [⟨.obj, "a"⟩] (.stmts [] fun _ => [.ret (call (n .tkPure) [(.var "a")])]) (ifdef := some .rtStart) (lean := true)]
  | .tkMapCore => [fn (lk .plain .plain [.tkWeak]) .obj [⟨.obj, "f"⟩, ⟨.obj, "t"⟩, ⟨.unsigned, "prio"⟩, ⟨.bool, "sync"⟩, ⟨.bool, "keep"⟩] (.stmts [] fun _ => [.ret (call (n .tkMap) [(.var "f"), (.var "t"), (.var "prio"), (.var "sync"), (.var "keep"), (lit 0)])]) (ifdef := some .rtStart) (lean := true)]
  | .tkBindCore => [fn (lk .plain .plain [.tkWeak]) .obj [⟨.obj, "x"⟩, ⟨.obj, "f"⟩, ⟨.unsigned, "prio"⟩, ⟨.bool, "sync"⟩, ⟨.bool, "keep"⟩] (.stmts [] fun _ => [.ret (call (n .tkBind) [(.var "x"), (.var "f"), (.var "prio"), (.var "sync"), (.var "keep"), (lit 0)])]) (ifdef := some .rtStart) (lean := true)]
  | .tkGetLean => [fn (lk .plain .plain [.tkWeak]) .obj [⟨.obj, "t"⟩] (.stmts [] fun _ => [.ret (call (n .tkGet) [(.var "t")])]) (ifdef := some .rtStart) (lean := true)]
  | .ioCheckCanceledCore => [fn (lk .plain .plain [.tkWeak]) .bool [] (.stmts [] fun _ => [.ret (.bin .ne (call (n .tkCheckCanceled) []) (lit 0))]) (ifdef := some .rtStart) (lean := true)]
  | .ioCancelCore => [fn (lk .plain .plain [.tkWeak]) .void [⟨.obj, "t"⟩] (.stmts [] fun _ => [.expr (call (n .tkCancel) [(.var "t")])]) (ifdef := some .rtStart) (lean := true)]
  | .ioGetTaskStateCore => [fn (lk .plain .plain [.tkWeak]) .u8 [⟨.obj, "t"⟩] (.stmts [] fun _ => [.ret (call (n .tkState) [(.var "t")])]) (ifdef := some .rtStart) (lean := true)]
  | .ioWaitAnyCore => [fn (lk .plain .plain [.tkWeak]) .obj [⟨.obj, "l"⟩] (.stmts [] fun _ => [.ret (call (n .tkWaitAny) [(.var "l")])]) (ifdef := some .rtStart) (lean := true)]
  | .ioAsTask => [fn (lk .plain .plain [.tkWeak]) .obj [⟨.obj, "act"⟩, ⟨.obj, "prio"⟩] (.stmts [] fun _ => [.ret (call (n .tkSpawn) [(.var "act"), (call "lean_unbox" [(.var "prio")]), (lit 1)])]) (ifdef := some .rtStart) (lean := true)]
  | .ioMapTask => [fn (lk .plain .plain [.tkWeak]) .obj [⟨.obj, "f"⟩, ⟨.obj, "t"⟩, ⟨.obj, "prio"⟩, ⟨.u8, "sync"⟩] (.stmts [] fun _ => [.ret (call (n .tkMap) [(.var "f"), (.var "t"), (call "lean_unbox" [(.var "prio")]), (.var "sync"), (lit 1), (lit 1)])]) (ifdef := some .rtStart) (lean := true)]
  | .ioBindTask => [fn (lk .plain .plain [.tkWeak]) .obj [⟨.obj, "t"⟩, ⟨.obj, "f"⟩, ⟨.obj, "prio"⟩, ⟨.u8, "sync"⟩] (.stmts [] fun _ => [.ret (call (n .tkBind) [(.var "t"), (.var "f"), (call "lean_unbox" [(.var "prio")]), (.var "sync"), (lit 1), (lit 1)])]) (ifdef := some .rtStart) (lean := true)]
  | .ioCheckCanceled => [fn (lk .plain .plain [.tkWeak]) .u8 [] (.stmts [] fun _ => [.ret (call (n .tkCheckCanceled) [])]) (ifdef := some .rtStart) (lean := true)]
  | .ioCancel => [fn (lk .plain .plain [.tkWeak]) .obj [⟨.obj, "t"⟩] (.stmts [] fun _ => [.expr (call (n .tkCancel) [(.var "t")]), .ret (call "lean_box" [(lit 0)])]) (ifdef := some .rtStart) (lean := true)]
  | .ioGetTaskState => [fn (lk .plain .plain [.tkWeak]) .u8 [⟨.obj, "t"⟩] (.stmts [] fun _ => [.ret (call (n .tkState) [(.var "t")])]) (ifdef := some .rtStart) (lean := true)]
  | .ioWait => [fn (lk .plain .plain [.tkWeak]) .obj [⟨.obj, "t"⟩] (.stmts [] fun _ => [.ret (call "lean_task_get_own" [(.var "t")])]) (ifdef := some .rtStart) (lean := true)]
  | .ioWaitAny => [fn (lk .plain .plain [.tkWeak]) .obj [⟨.obj, "l"⟩] (.stmts [] fun _ => [.decl .obj "v" (call "lean_task_get" [(call (n .tkWaitAny) [(.var "l")])]), .expr (call "lean_inc" [(.var "v")]), .ret (.var "v")]) (ifdef := some .rtStart) (lean := true)]
  | .ioPromiseNew => [fn (lk .plain .plain [.tkWeak]) .obj [] (.stmts [] fun _ => [.ret (call (n .tkPromiseNew) [])]) (ifdef := some .rtStart) (lean := true)]
  | .ioPromiseResolve => [fn (lk .plain .plain [.tkWeak]) .obj [⟨.obj, "v"⟩, ⟨.obj, "p"⟩] (.stmts [] fun _ => [.expr (call (n .tkPromiseResolve) [(.var "v"), (.var "p")]), .ret (call "lean_box" [(lit 0)])]) (ifdef := some .rtStart) (lean := true)]
  | .ioPromiseResultOpt => [fn (lk .plain .plain [.tkWeak]) .obj [⟨.obj, "p"⟩] (.stmts [] fun _ => [.ret (call (n .tkPromiseResult) [(.var "p")])]) (ifdef := some .rtStart) (lean := true)]
  | .tkReleaseRt => [fn (lk .plain .plain [.tkWeak]) .void [⟨.obj, "t"⟩] (.stmts [] fun _ => [.expr (call (n .tkRelease) [(.var "t")])]) (ifdef := some .rtStart)]
  | .tkPromiseReleaseRt => [fn (lk .plain .plain [.tkWeak]) .void [⟨.obj, "p"⟩] (.stmts [] fun _ => [.expr (call (n .tkPromiseRelease) [(.var "p")])]) (ifdef := some .rtStart)]
  | .tkWaitRt => [fn (lk .plain .plain [.tkWeak]) .obj [⟨.obj, "t"⟩] (.stmts [] fun _ => [.ret (call (n .tkGet) [(.var "t")])]) (ifdef := some .rtStart)]
  | .tkFinalizeRt => [fn (lk .plain .plain [.tkWeak]) .void [] (.stmts [] fun _ => [.expr (call (n .tkFinalize) [])]) (ifdef := some .rtStart)]
  | .lamSmall => allocFace true .small
  | .lamAlloc => allocFace true .alloc
  | .lamFree => allocFace true .free
  | .lamUsable => allocFace true .usable
  | .lamDetach => allocFace true .detach
  | .lamLive => allocFace true .live
  | .laSmall => allocFace false .small
  | .laAlloc => allocFace false .alloc
  | .laFree => allocFace false .free
  | .laUsable => allocFace false .usable
  | .laDetach => allocFace false .detach
  | .laLive => allocFace false .live
  | .spanTake => [fn lk .size [⟨.size, "n"⟩, ⟨.size, "al"⟩]]
  | .spanGive => [fn lk .void [⟨.size, "a"⟩, ⟨.size, "n"⟩]]
  | .copyString => [fn (lk .plain .plain [.noinline]) .objRes [⟨.objArg, "s"⟩, ⟨.size, "cap"⟩]]
  | .copyStringNl => [fn (lk .plain .plain [.noinline]) .objRes [⟨.objArg, "s"⟩, ⟨.size, "cap"⟩]]
  | .copySArray => [fn (lk .plain .plain [.noinline]) .objRes [⟨.objArg, "a"⟩, ⟨.size, "cap"⟩]]
  | .copySArrayNl => [fn (lk .plain .plain [.noinline]) .objRes [⟨.objArg, "a"⟩, ⟨.size, "cap"⟩]]
  | .copyExpandArray => [fn (lk .plain .plain [.noinline]) .objRes [⟨.objArg, "a"⟩, ⟨.bool, "expand"⟩]]
  | .copyExpandArrayNl => [fn (lk .plain .plain [.noinline]) .objRes [⟨.objArg, "a"⟩, ⟨.bool, "expand"⟩]]
  | .arrayPush => [fn (lk .plain .plain [.noinline]) .obj [⟨.objArg, "a"⟩, ⟨.objArg, "v"⟩]]
  | .byteArrayPush => [fn (lk .plain .plain [.noinline]) .objRes [⟨.objArg, "a"⟩, ⟨.u8, "b"⟩]]
  | .byteArrayCopySlice => [fn (lk .plain .plain [.noinline]) .objRes [⟨.bobjArg, "src"⟩, ⟨.objArg, "so"⟩, ⟨.objArg, "dest"⟩, ⟨.objArg, "d"⟩, ⟨.objArg, "len"⟩, ⟨.u8, "exact"⟩]]
  | .mkArray => [fn (lk .plain .plain [.noinline]) .objRes [⟨.objArg, "n"⟩, ⟨.objArg, "v"⟩] (.stmts [] fun e => [.ret (call e [call "lean_box" [(lit 0)], (.var "n"), (.var "v")])])]
  | .sarrayEqCold => [fn (lk .plain .plain [.noinline]) .bool [⟨.bobjArg, "a1"⟩, ⟨.bobjArg, "a2"⟩]]
  | .stringHash => [fn (lk .plain .plain [.noinline]) .u64 [⟨.bobjArg, "s"⟩]]
  | .byteArrayHash => [fn (lk .plain .plain [.noinline]) .u64 [⟨.bobjArg, "a"⟩]]
  | .stringToUtf8 => [fn (lk .plain .plain [.noinline]) .objRes [⟨.objArg, "s"⟩]]
  | .stringFromUtf8 => [fn (lk .plain .plain [.noinline]) .objRes [⟨.objArg, "a"⟩]]
  | .stringValidateUtf8 => [fn (lk .plain .plain [.noinline]) .u8 [⟨.bobjArg, "a"⟩]]
  | .mkStringUnchecked => [fn (lk .plain .plain [.noinline]) .objRes [⟨.ptr .charConst, "s"⟩, ⟨.size, "sz"⟩, ⟨.size, "len"⟩]]
  | .stringPushCold => [fn (lk .plain .plain [.noinline]) .objRes [⟨.objArg, "s"⟩, ⟨.u32, "c"⟩]]
  | .stringUtf8Set => [fn lk .objRes [⟨.objArg, "s"⟩, ⟨.bobjArg, "i"⟩, ⟨.u32, "c"⟩]]
  | .stringUtf8Get => [fn lk .u32 [⟨.bobjArg, "s"⟩, ⟨.bobjArg, "i"⟩]]
  | .stringEqCold => [fn (lk .plain .plain [.noinline]) .bool [⟨.bobjArg, "a"⟩, ⟨.bobjArg, "b"⟩]]
  | .stringLt => [fn (lk .plain .plain [.noinline]) .bool [⟨.bobjArg, "a"⟩, ⟨.bobjArg, "b"⟩]]
  | .stringCompare => [fn (lk .plain .plain [.noinline]) .u8 [⟨.bobjArg, "a"⟩, ⟨.bobjArg, "b"⟩]]
  | .byteArrayLt => [fn (lk .plain .plain [.noinline]) .bool [⟨.bobjArg, "a"⟩, ⟨.bobjArg, "b"⟩]]
  | .byteArrayCompare => [fn (lk .plain .plain [.noinline]) .u8 [⟨.bobjArg, "a"⟩, ⟨.bobjArg, "b"⟩]]
  | .stringMemcmp => [fn (lk .plain .plain [.noinline]) .u8 [⟨.bobjArg, "a"⟩, ⟨.bobjArg, "b"⟩, ⟨.bobjArg, "l"⟩, ⟨.bobjArg, "r"⟩, ⟨.bobjArg, "n"⟩]]
  | .stringMemcmpLt => [fn (lk .plain .plain [.noinline]) .u8 [⟨.bobjArg, "a"⟩, ⟨.bobjArg, "b"⟩, ⟨.bobjArg, "l"⟩, ⟨.bobjArg, "r"⟩, ⟨.bobjArg, "n"⟩]]
  | .stringMemcmpCompare => [fn (lk .plain .plain [.noinline]) .u8 [⟨.bobjArg, "a"⟩, ⟨.bobjArg, "b"⟩, ⟨.bobjArg, "l"⟩, ⟨.bobjArg, "r"⟩, ⟨.bobjArg, "n"⟩]]
  | .stringUtf8Extract => [fn (lk .plain .plain [.noinline]) .objRes [⟨.bobjArg, "s"⟩, ⟨.bobjArg, "b"⟩, ⟨.bobjArg, "e"⟩] (.stmts [] fun f => [.ret (call f [(.var "s"), (.var "b"), (.var "e")])])]
  | .stringAppend => [fn (lk .plain .plain [.noinline]) .objRes [⟨.objArg, "a"⟩, ⟨.bobjArg, "b"⟩] (.stmts [] fun f => [.ret (call f [(.var "a"), (.var "b")])])]
  | .mkStringFromBytes => [fn (lk .plain .plain [.noinline]) .objRes [⟨.ptr .charConst, "s"⟩, ⟨.size, "sz"⟩]]
  | .mkStringFromBytesUnchecked => [fn (lk .plain .plain [.noinline]) .objRes [⟨.ptr .charConst, "s"⟩, ⟨.size, "sz"⟩]]
  | .mkAsciiStringUnchecked => [fn (lk .plain .plain [.noinline]) .objRes [⟨.ptr .charConst, "s"⟩]]
  | .stringGetFastCold => [fn (lk .plain .plain [.noinline]) .u32 [⟨.ptr .charConst, "s"⟩, ⟨.size, "i"⟩, ⟨.size, "n"⟩, ⟨.u8, "c"⟩]]
  | .stringNextFastCold => [fn (lk .plain .plain [.noinline]) .objRes [⟨.size, "i"⟩, ⟨.u8, "c"⟩]]
  | .mkString => [fn (lk .plain .plain [.noinline]) .objRes [⟨.ptr .charConst, "s"⟩]]
  | .decRefCold => [fn lk .void [⟨.obj, "o"⟩]]
  | .incRefHugeN => [fn lk .void [⟨.obj, "o"⟩, ⟨.size, "n"⟩]]
  | .markPersistentFn => [fn (lk .static) .objRes [⟨.objArg, "o"⟩] (.stmts [] fun _ => [.expr (call (n .markPersistent) [(.var "o")]), .ret (call "lean_box" [(lit 0)])])]
  | .markMtFn => [fn (lk .static) .objRes [⟨.objArg, "o"⟩] (.stmts [] fun _ => [.expr (call (n .markMt) [(.var "o")]), .expr (call "hpl_dec" [(.var "o")]), .ret (call "lean_box" [(lit 0)])])]
  | .markPersistent => [fn lk .void [⟨.obj, "o"⟩] (markBody .markPersistentFn)]
  | .markMt => [fn lk .void [⟨.obj, "o"⟩] (markBody .markMtFn)]
  | .runtimeMarkMt => [fn lk .objRes [⟨.objArg, "a"⟩] (.stmts [] fun _ => [.expr (call (n .markMt) [(.var "a")]), .ret (.var "a")])]
  | .runtimeMarkPersistent => [fn lk .objRes [⟨.objArg, "a"⟩] (.stmts [] fun _ => [.expr (call (n .markPersistent) [(.var "a")]), .ret (.var "a")])]
  | .runtimeForget => [fn lk .objRes [⟨.objArg, "o"⟩] .unit]
  | .objectByteSize => [fn lk .size [⟨.obj, "o"⟩]]
  | .objectDataByteSize => [fn lk .size [⟨.obj, "o"⟩]]
  | .registerExternalClass => [fn lk (.ptr .extClass) [⟨.finalizeProc, "f"⟩, ⟨.foreachProc, "g"⟩]]
  | .onceObj => onceFace .obj
  | .onceU8 => onceFace .u8
  | .onceU16 => onceFace .u16
  | .onceU32 => onceFace .u32
  | .onceU64 => onceFace .u64
  | .onceUsize => onceFace .usize
  | .onceF32 => onceFace .f32
  | .onceF64 => onceFace .f64
  | .thunkGetCore => [fn lk .bobjRes [⟨.bobjArg, "t"⟩]]
  | .stMkRef => [fn lk .objRes [⟨.objArg, "a"⟩]]
  | .stRefGet => [fn lk .objRes [⟨.bobjArg, "r"⟩]]
  | .stRefTake => [fn lk .objRes [⟨.bobjArg, "r"⟩]]
  | .stRefPut => [fn lk .objRes [⟨.bobjArg, "r"⟩, ⟨.objArg, "a"⟩] .unit]
  | .stRefSwap => [fn lk .objRes [⟨.bobjArg, "r"⟩, ⟨.objArg, "a"⟩]]
  | .stRefPtrEq => [fn lk .u8 [⟨.bobjArg, "r1"⟩, ⟨.bobjArg, "r2"⟩]]
  | .panicFn => [fn (lk .plain .plain [.cold, .noinline]) .obj [⟨.obj, "default_val"⟩, ⟨.obj, "msg"⟩]]
  | .panicFnBorrowed => [fn (lk .plain .plain [.cold, .noinline]) .obj [⟨.bobjArg, "default_val"⟩, ⟨.obj, "msg"⟩]]
  | .setPanicMessages => [fn (lk .plain .plain [.cold, .noinline]) .void [⟨.bool, "flag"⟩]]
  | .arrayGetPanic => [fn (lk .plain .plain [.cold, .noinline]) .objRes [⟨.objArg, "def_val"⟩]]
  | .arraySetPanic => [fn (lk .plain .plain [.cold, .noinline]) .objRes [⟨.objArg, "a"⟩, ⟨.objArg, "v"⟩]]
  | .dbgTrace => [fn (lk .plain .plain [.cold, .noinline]) .obj [⟨.objArg, "s"⟩, ⟨.objArg, "fn"⟩]]
  | .dbgTraceIfShared => [fn (lk .plain .plain [.cold, .noinline]) .obj [⟨.bobjArg, "s"⟩, ⟨.objArg, "a"⟩]]
  | .dbgSleep => [fn (lk .plain .plain [.cold, .noinline]) .obj [⟨.u32, "ms"⟩, ⟨.objArg, "fn"⟩]]
  | .optionGetOrBlock => [fn (lk .plain .plain [.cold, .noinline]) .objRes [⟨.objArg, "o"⟩]]
  | .getStdout => [fn lk .objRes []]
  | .getStderr => [fn lk .objRes []]
  | .getCurrentTime => [fn lk .objRes []]
  | .setStdout => [fn lk .objRes [⟨.objArg, "s"⟩]]
  | .setStderr => [fn lk .objRes [⟨.objArg, "s"⟩]]
  | .exitFlush => [fn lk .void []]
  | .hFinalize => [fn (lk .static) .void [⟨.ptr .void, "p"⟩]]
  | .hForeach => [fn (lk .static) .void [⟨.ptr .void, "p"⟩, ⟨.bobjArg, "fn"⟩] (.stmts [] fun _ => [.expr (.cast .void (.var "p")), .expr (.cast .void (.var "fn"))])]
  | .hClass => [{ shape := .var (lk .plain .plain [.weak]) .extClass (.braces [.var (n .hFinalize), .var (n .hForeach)]) }]
  | .hFlushAll => [fn (lk .plain .plain [.weak]) .void []]
  | .getStdin => [fn (lk .plain .plain [.weak]) .objRes []]
  | .setStdin => [fn (lk .plain .plain [.weak]) .objRes [⟨.objArg, "s"⟩]]
  | .bnAlloc => [fn (lk .static .hint) .obj [⟨.size, "k"⟩]]
  | .bnFinish => [fn (lk .static .hint) .obj [⟨.obj, "r"⟩]]
  | .bnFinishInt => [fn (lk .static .hint) .obj [⟨.obj, "r"⟩, ⟨.u8, "neg"⟩]]
  | .bnGet => [fn (lk .static .hint) .u64 [⟨.bobjArg, "r"⟩, ⟨.size, "i"⟩]]
  | .bnSet => [fn (lk .static .hint) .obj [⟨.obj, "r"⟩, ⟨.size, "i"⟩, ⟨.u64, "v"⟩]]
  | .bnSetOwn => [fn (lk .static .hint) .obj [⟨.obj, "r"⟩, ⟨.size, "i"⟩, ⟨.u64, "v"⟩]]
  | .bnLimb => [fn (lk .static .hint) .u64 [⟨.bobjArg, "n"⟩, ⟨.size, "i"⟩]]
  | .bnSize => [fn (lk .static .hint) .size [⟨.bobjArg, "n"⟩]]
  | .bnIView => [fn (lk .static .hint) .obj [⟨.bobjArg, "x"⟩]]
  | .bnIsNeg => [fn (lk .static .hint) .u8 [⟨.bobjArg, "x"⟩]]
  | .bnTooBig => [fn (lk .static .plain [.noinline, .cold]) .obj [⟨.bobjArg, "msg"⟩] (.stmts [] fun e => [.ret (.cast .obj (call e [(.var "msg")]))])]
  | .strReserve => [fn (lk .static .always) .obj [⟨.obj, "s"⟩, ⟨.size, "n"⟩, ⟨.size, "extra"⟩]]
  | .baReserve => [fn (lk .static .always) .obj [⟨.obj, "a"⟩, ⟨.size, "n"⟩, ⟨.u8, "exact"⟩]]
  | .faReserve => [fn (lk .static .always) .obj [⟨.obj, "a"⟩, ⟨.size, "n"⟩, ⟨.u8, "exact"⟩]]
  | .noRoom => [{ shape := .proto (lk .extern) .obj [.obj, .size, .u8], when := .absent }]
  | .strPushChar => [fn (lk .static .always) .obj [⟨.obj, "s"⟩, ⟨.u32, "c"⟩]]
  | .strOfArray => [fn (lk .static .hint) .obj [⟨.bobjArg, "a"⟩]]
  | .utf8Count => [fn (lk .static .hint) .size [⟨.size, "p"⟩, ⟨.size, "n"⟩]]
  | .baRoom => [fn (lk .static .hint) .obj [⟨.obj, "a"⟩, ⟨.size, "n"⟩, ⟨.u8, "exact"⟩], fn (lk .static .hint) .obj [⟨.obj, "a"⟩, ⟨.size, "n"⟩, ⟨.u8, "exact"⟩] (.stmts [] fun _ => [.ret (call (n .noRoom) [(.var "a"), (.var "n"), (.var "exact")])]) (when := .absent)]
  | .faRoom => [fn (lk .static .hint) .obj [⟨.obj, "a"⟩, ⟨.size, "n"⟩, ⟨.u8, "exact"⟩], fn (lk .static .hint) .obj [⟨.obj, "a"⟩, ⟨.size, "n"⟩, ⟨.u8, "exact"⟩] (.stmts [] fun _ => [.ret (call (n .noRoom) [(.var "a"), (.var "n"), (.var "exact")])]) (when := .absent)]
  | .allocSmallObjectCore => [fn (lk .plain .hint [.rtAlways, .leanMalloc]) .obj [⟨.unsigned, "sz"⟩] (ifdef := some .rtMain)]
  | .incHeartbeat => [fn (lk .plain .plain [.rtHot, .rtAlways]) .void []]
  | .allocObject => [fn (lk .plain .plain [.rtHot]) .obj [⟨.size, "sz"⟩]]
  | .freeObject => [fn (lk .plain .plain [.rtHot]) .void [⟨.obj, "o"⟩]]
  | .allocCtor => [fn (lk .static .hint [.rtAlways]) .obj [⟨.unsigned, "tag"⟩, ⟨.unsigned, "num_objs"⟩, ⟨.unsigned, "scalar_sz"⟩]]
  | .apply .n | .apply .m => applyArr
  | .apply (.fixed arity) => applyK arity
  | .revPrefix => []
  | .internalPanic => []
  | .internalPanicOutOfMemory => []
  | .internalPanicUnreachable => []
  | .internalPanicRcOverflow => []
  | .internalPanicOverflow => []
  | .notifyAssert => []
  | .ioExit => []
  | .ioForceExit => []
  | .leanSorry => []
  | .platformNbits => []
  | .platformWindows => []
  | .platformOsx => []
  | .platformLinux => []
  | .platformEmscripten => []
  | .initializeThread => []
  | .finalizeThread => []
  | .floatOfBits => [fn (lk .static .always) .double [⟨.u64, "u"⟩] (bitsBody .f64 "d" "u" "d" (call "__builtin_nan" [.str ""]))]
  | .floatToBits => [fn (lk .static .always) .u64 [⟨.double, "d"⟩] (bitsBody .u64 "u" "d" "d" (.lit (.u64 0x7ff8000000000000)))]
  | .floatIsnan => [fn (lk .static .always) .u8 [⟨.double, "a"⟩] (.stmts [] fun _ => [.ret (.bin .ne (call "__builtin_isnan" [(.var "a")]) (lit 0))])]
  | .floatIsinf => [fn (lk .static .always) .u8 [⟨.double, "a"⟩] (.stmts [] fun _ => [.ret (.bin .ne (call "__builtin_isinf" [(.var "a")]) (lit 0))])]
  | .floatIsfinite => [fn (lk .static .always) .u8 [⟨.double, "a"⟩] (.stmts [] fun _ => [.ret (.bin .ne (call "__builtin_isfinite" [(.var "a")]) (lit 0))])]
  | .float32OfBits => [fn (lk .static .always) .float [⟨.u32, "u"⟩] (bitsBody .f32 "f" "u" "f" (call "__builtin_nanf" [.str ""]))]
  | .float32ToBits => [fn (lk .static .always) .u32 [⟨.float, "f"⟩] (bitsBody .u32 "u" "f" "f" (.lit (.decU 0x7fc00000)))]
  | .float32Isnan => [fn (lk .static .always) .u8 [⟨.float, "a"⟩] (.stmts [] fun _ => [.ret (.bin .ne (call "__builtin_isnan" [(.var "a")]) (lit 0))])]
  | .float32Isinf => [fn (lk .static .always) .u8 [⟨.float, "a"⟩] (.stmts [] fun _ => [.ret (.bin .ne (call "__builtin_isinf" [(.var "a")]) (lit 0))])]
  | .float32Isfinite => [fn (lk .static .always) .u8 [⟨.float, "a"⟩] (.stmts [] fun _ => [.ret (.bin .ne (call "__builtin_isfinite" [(.var "a")]) (lit 0))])]

open C.Top (staticFn)

private def invoke (f : String) (as : List C.Expr := []) : C.Stmt := .call none (.c (.var f)) as

private def unused (x : String) : C.Stmt := .expr (.cast .void (.var x))

private def words (xs : List String) : List (C.Ty × String) := xs.map (.size, ·)

private def unitFn (f : String) (ps : List String) (ss : List C.Stmt) (inl : C.Inl := .hint) : C.Top :=
  staticFn .u8 f (words ps) (ss ++ [.ret (lit 0)]) inl

private def thrInfo (threads stays : Bool) : List C.Top :=
  [staticFn .size "hpl_thr_limit" [] [.ret (if threads then call "hpl_par_threads" [] else lit 1)],
   staticFn .u8 "hpl_thr_stays" [] [.ret (lit (if stays then 1 else 0))]]

private def thrPthread : List C.Top :=
  let mu := C.Expr.addr (.var "hpl_thr_mu")
  let cv := C.Expr.addr (.var "hpl_thr_cv")
  let read := call "__atomic_load_n" [.cast (.ptr .size) (.var "a"), .var "__ATOMIC_SEQ_CST"]
  let locked (s : C.Stmt) := [invoke "pthread_mutex_lock" [mu], s, invoke "pthread_mutex_unlock" [mu]]
  let park := C.Stmt.forLoop [] (.bin .eq read (.var "v")) [] (invoke "pthread_cond_wait" [cv, mu])
  let weak := lk .hidden .plain [.weak]
  [.item (.global weak (.named "pthread_mutex_t") "hpl_thr_mu" (some (.var "PTHREAD_MUTEX_INITIALIZER"))),
   .item (.global weak (.named "pthread_cond_t") "hpl_thr_cv" (some (.var "PTHREAD_COND_INITIALIZER")))] ++
  thrInfo true false ++ [
    unitFn "hpl_thr_park" ["a", "v"] (locked park) .plain,
    unitFn "hpl_thr_unpark" ["a"] (unused "a" :: locked (invoke "pthread_cond_broadcast" [cv])) .plain]

private def thrLean : List C.Top :=
  let work := C.Expr.var "hpl_thr_work_clo"
  let box (e : C.Expr) := call "lean_box" [e]
  let alloc (name : String) (arity captures : Nat) :=
    call "lean_alloc_closure" [.cast (.ptr .void) (.var name), lit arity, lit captures]
  let spawn (c : C.Expr) (prio : Nat) := invoke "hpl_dec" [call "lean_task_spawn_core" [c, lit prio, .var "true"]]
  let job := C.Expr.var "job"
  let c := C.Expr.var "c"
  thrPthread ++ [
    staticFn .obj "hpl_thr_task_work" [(.obj, "u")] [
      unused "u", invoke (n .parWork), .ret (box (lit 0))] .plain,
    staticFn .obj "hpl_thr_task_job" [(.obj, "j"), (.obj, "u")] [
      unused "u", invoke (n .parRunJob) [.rd .unbox [.var "j"]], .ret (box (lit 0))] .plain,
    .item (.global (lk .static) .obj "hpl_thr_work_clo" none),
    .item (.global (lk .static) (.named "pthread_once_t") "hpl_thr_once" (some (.var "PTHREAD_ONCE_INIT"))),
    staticFn .void "hpl_thr_work_init" [] [
      .assign "hpl_thr_work_clo" (alloc "hpl_thr_task_work" 1 0), invoke "lean_mark_persistent" [work]] .plain,
    unitFn "hpl_thr_more" ["job"] [
      .when job (.block [.decl .obj "c" (alloc "hpl_thr_task_job" 2 1),
        invoke "lean_closure_set" [c, lit 0, box job], spawn c 9, .ret (lit 0)]),
      invoke "pthread_once" [.addr (.var "hpl_thr_once"), .var "hpl_thr_work_init"], spawn work 0] .plain]

private def thrHpl : List C.Top :=
  let stack (e : C.Expr) := C.Top.valueMacro "HPL_THR_STACK" (.paren (szc e))
  let endian := C.Expr.paren (.bin .eq (.var "__BYTE_ORDER__") (.var "__ORDER_BIG_ENDIAN__"))
  let word := call "hpl_thr_word" [.var "a"]
  let seed := C.Stmt.expr (C.FnMacro.tsanSeed.call [])
  let j := C.Expr.var "j"
  let job := C.Expr.var "job"
  let start := call "hpl_plat_thread_start" [.var "hpl_thr_entry", .cast (.ptr .void) job, .var "HPL_THR_STACK"]
  [.ifs [(.link .stackSize, [stack (.var C.LinkCond.stackSize.macro)])] [stack (lit 0)],
   staticFn (.ptr .u32) "hpl_thr_word" (words ["a"]) [.ret (.bin .add (.cast (.ptr .u32) (.var "a")) endian)]] ++
  thrInfo true true ++ [
    unitFn "hpl_thr_park" ["a", "v"] [invoke "hpl_plat_park" [word, .cast .u32 (.var "v")]],
    unitFn "hpl_thr_unpark" ["a"] [invoke "hpl_plat_unpark" [word]],
    .ifs [(.defined (.knob .tsanControl), [
      .item (.global (lk .static) .int "hpl_tsan_control" none),
      .fnMacro .tsanSeed (.once [.assign "hpl_tsan_control" (.bin .add (.var "hpl_tsan_control") (lit 1))])])]
      [.fnMacro .tsanSeed (.expr (.paren (.cast .void (lit 0))))],
    staticFn .void "hpl_thr_entry" [(.ptr .void, "j")] [
      seed, invoke "hpl_thread_attach",
      .ite j (.block [invoke (n .parRunJob) [szc j], invoke "hpl_thread_detach"]) (invoke (n .parWork))] .plain,
    unitFn "hpl_thr_more" ["job"] [
      .when (.bin .land (.bin .ne start (lit 0)) job) (invoke (n .parRunJob) [job]), seed] .plain]

private def thrSequential : List C.Top :=
  let job := C.Expr.var "job"
  thrInfo false false ++ [
    unitFn "hpl_thr_park" ["a", "v"] [unused "a", unused "v"],
    unitFn "hpl_thr_unpark" ["a"] [unused "a"],
    unitFn "hpl_thr_more" ["job"] [.ite job (invoke (n .parRunJob) [job]) (invoke (n .parWork))] .plain]

private def parPrelude : List C.Top :=
  [.item (.global (lk .hidden .plain [.weak, .aligned 64]) (.arrN .size 16) "hpl_par_pool_w" none),
   staticFn .size "hpl_par_pool" [] [.ret (szc (.var "hpl_par_pool_w"))],
   .item (.proto (lk .static) .void (n .parWork) []),
   .item (.proto (lk .static) .void (n .parRunJob) (words ["j"])),
   .ifs [(.link .rtStart, [.ifs [(.link .platThreads, thrHpl)] thrSequential])]
     [.include "pthread.h", .ifs [(.not (.defined (.knob .thrSched)), thrLean)] []]]

private def taskObjects : List C.Top :=
  let o := C.Expr.var "o"
  let op (f g : String) := unitFn ("hpl_tk_" ++ f) ["o"] [invoke g [.cast .obj o]]
  [staticFn .size "hpl_tk_alloc" (words ["bytes", "tag", "mt"]) [
    .decl .obj "o" (call "lean_alloc_small_object" [.cast .uint (.var "bytes")]),
    invoke "lean_set_st_header" [o, .cast .uint (.var "tag"), lit 0],
    .when (.var "mt") (.set (.arrow o "m_rc") (.neg (lit 1))), .ret (szc o)],
   op "free" "lean_free_object", op "inc" "lean_inc", op "dec" "hpl_dec", op "mark_mt" "lean_mark_mt"]

private def taskPrelude : List C.Top :=
  let obj (x : String) := C.Expr.cast .obj (.var x)
  let app (xs : List String) :=
    let k := toString xs.length
    let ps := "f" :: xs
    staticFn .size ("hpl_tk_apply" ++ k) (words ps) [.ret (szc (call (ApplyEntry.fixed xs.length).leanSym (ps.map obj)))]
  let std (e : C.Expr) := staticFn .size "hpl_tk_std" [] [.ret e]
  let r := C.Expr.var "r"
  [.item (.proto (lk .static) .void (n .tkRunC) (words ["j"])),
   .item (.global (lk .hidden .plain [.weak, .tls]) .size "hpl_tk_cur_w" none),
   .ifs [(.not (.defined (.knob .tkObjs)), taskObjects)] [],
   app ["a"], app ["a", "b"],
   staticFn .size "hpl_tk_some" (words ["v"]) [
     .decl .obj "r" (call "lean_alloc_ctor" [lit 1, lit 1, lit 0]),
     invoke "lean_ctor_set" [r, lit 0, obj "v"], .ret (szc r)],
   staticFn .size "hpl_tk_cur" [] [.ret (.var "hpl_tk_cur_w")],
   unitFn "hpl_tk_set_cur" ["t"] [.assign "hpl_tk_cur_w" (.var "t")],
   staticFn .size "hpl_tk_run_code" [] [.ret (szc (.var (n .tkRunC)))],
   .ifs [(.link .rtStart, [std (szc (.var "hpl_rt_cur_std"))])] [std (lit 0)]]

private def isObj : CTy → Bool
  | .obj | .objArg | .objRes | .bobjArg | .bobjRes => true
  | _ => false

private def isPtr (t : CTy) : Bool := isObj t || (t matches .ptr _ | .fn0 _ | .finalizeProc | .foreachProc)

private def retOf (t : CTy) (e : C.Expr) : C.Expr :=
  if isObj t then .cast .obj e else if (t matches .ptr _) then .cast t.c e else e

def faceTop (f : Face) (name callee : String) : C.Top :=
  match f.shape with
  | .fn l ret ps body =>
    let c := call callee (ps.map fun p => if isPtr p.ty then szc (.var p.name) else .var p.name)
    let (locals, b) : List (C.Ty × String) × List C.Stmt := match body with
      | .fwd => ([], if ret == CTy.void then [.expr (.cast .void c)] else [.ret (retOf ret c)])
      | .unit => ([], [.expr (.cast .void c), .ret (call "lean_box" [lit 0])])
      | .stmts ls t => (ls, t callee)
    .item (.fn { link := l, ret := ret.c, sym := name, params := ps.map fun p => (p.ty.c, p.name), locals, body := b })
  | .proto l ret ts => .item (.proto l ret.c name (ts.map fun t => (t.c, "")))
  | .var l ty init => .item (.global l ty.c name (some init))
  | .define m as => .attrMacro m as

def groupPrelude : Group → List C.Top
  | .par => parPrelude
  | .task => taskPrelude
  | _ => []

def preludes (has : Group → Bool) : List C.Top :=
  (blocks.flatMap (·.groups)).filter has |>.flatMap groupPrelude

private def wrap (xs : List (Option C.LinkCond × C.Top)) : List C.Top :=
  let close (c : Option C.LinkCond) (b : List C.Top) : List C.Top := match c with
    | some c => if b.isEmpty then [] else [.ifs [(.link c, b)] []]
    | none => b
  let (s, b, last) := xs.foldl (init := (([] : List C.Top), ([] : List C.Top), (none : Option C.LinkCond))) fun (s, b, cur) (c, t) =>
    if c == cur then (s, b ++ [t], cur) else (s ++ close cur b, [t], c)
  s ++ close last b

def glue {m : Type → Type} [Monad m] (call : Lean.Name → m String) (has : Lean.Name → Bool) (split : Bool) (b : Block) : m (List C.Top) := do
  let gOn (g : Group) : Bool := g.decls.any has || (g.decls.isEmpty && has g.key)
  let on := b.groups.head?.any gOn
  let live (g : Group) (r : Row) : Bool := on && match r.decl? with
    | some d => has d
    | none => gOn g
  let mut out : Array (Option C.LinkCond × C.Top) := #[]
  for g in b.groups do
    for r in g.rows do
      for f in faces r do
        let keep := match f.when, r.decl? with
          | .present, _ => live g r
          | .unsplit, _ => live g r && !split
          | .absent, some _ => !live g r
          | .absent, none => !(g.rows.all fun q => q.decl?.isNone || live g q)
        unless keep do continue
        let callee ← match r.decl? with
          | some d => if has d then call d else pure ""
          | none => pure ""
        out := out.push (f.ifdef, faceTop f (if f.lean then r.entry.leanSym.getD "" else r.name) callee)
  return wrap out.toList

def mainGlobals : List String :=
  let rows := order.map fun r => (r, faces r)
  let weak := C.Attr.weak :: rows.flatMap fun (_, fs) => fs.filterMap fun f => match f.shape with
    | .define m attrs => if attrs.contains .weak then some m else none
    | _ => none
  rows.filterMap fun (r, fs) =>
    if fs.any (fun f => match f.shape with
      | .fn l .. | .var l .. => l.scope != .static && !l.attrs.any weak.contains
      | _ => false) then some r.name else none

def plainTops (g : Group) : List C.Top := Id.run (glue (fun _ => pure "") (fun _ => true) false ⟨[g], .item⟩)

def plain (g : Group) : String := String.join ((plainTops g).map (·.print))

def protos (g : Group) : List C.Top := g.rows.flatMap fun r => (faces r).filterMap fun f => match f.shape, f.when with
  | .fn l ret ps _, .present =>
    some (.item (.proto { scope := if l.scope == .static then .static else .plain, inl := if l.inl == .plain then .plain else .hint } ret.c r.name (ps.map fun p => (p.ty.c, p.name))))
  | _, _ => none

end Hpl.RtGlue
