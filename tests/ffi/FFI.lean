module
public import Leaner.Annot.CLayout

@[c_layout] public structure Vtx where
  x : Float32
  y : Float32
  z : Float32
  u : Float32
  v : Float32
  deriving Inhabited

@[c_layout] public structure Mixed where
  tag : UInt8
  w : Float
  d : Int16
  on : Bool
  id : UInt32
  pos : Vtx
  deriving Inhabited

@[extern "vtx_scale_lean", c_ffi vtx_scale] public opaque vtxScale (xs : Array Vtx) (k : Float32) : Array Vtx
@[extern "vtx_sum_lean", c_ffi vtx_sum] public opaque vtxSum (xs : @& Array Vtx) : Float32
@[extern "vtx_max_lean", c_ffi vtx_max] public opaque vtxMax (xs : Array Vtx) : Float32
@[extern "vtx_addr_lean", c_ffi vtx_addr] public opaque vtxAddr (xs : @& Array Vtx) : USize
@[extern "mixed_bump_lean", c_ffi mixed_bump] public opaque mixedBump (xs : Array Mixed) (by_ : Int16) : Array Mixed
@[extern "mixed_mk_lean", c_ffi mixed_mk] public opaque mixedMk (p : Vtx) (tag : UInt8) (d : Int16) (w : Float) : Mixed
@[extern "f64_axpy_lean", c_ffi f64_axpy] public opaque axpy (a : Float) (xs : @& Array Float) (ys : Array Float) : Array Float
@[extern "ffi_layout_errors_lean", c_ffi ffi_layout_errors] public opaque layoutErrors (seed : UInt8) : UInt32
@[extern "bytes_xor_lean", c_ffi bytes_xor] public opaque bytesXor (bs : ByteArray) (k : UInt8) : ByteArray
@[extern "f64s_sum_lean", c_ffi f64s_sum] public opaque f64sSum (xs : @& FloatArray) : Float
@[extern "ffi_tick_lean", c_ffi ffi_tick] public opaque tick (u : Unit) : IO UInt32
@[extern "ffi_note_lean", c_ffi ffi_note] public opaque note (x : UInt16) : IO Unit
@[extern "ffi_peek_lean", c_ffi ffi_peek] public opaque peek (x : UInt16) : BaseIO UInt32

@[noinline] public def mkVtx (n : Nat) : Array Vtx := Id.run do
  let mut a := Array.emptyWithCapacity n
  for i in [0:n] do
    let f := Float32.ofNat i
    a := a.push { x := f, y := f + 1, z := f + 2, u := f * 0.5, v := f * 0.25 }
  return a

@[noinline] public def scaleUnique (n : Nat) (k : Float32) : Float32 × Bool :=
  let a := mkVtx n
  let p0 := vtxAddr a
  let b := vtxScale a k
  (vtxSum b, p0 == vtxAddr b)

@[noinline] public def scaleShared (a : Array Vtx) (k : Float32) : Float32 × Float32 × Bool :=
  let b := vtxScale a k
  (vtxSum a, vtxSum b, vtxAddr a == vtxAddr b)

@[noinline] public def frames (n m : Nat) : Float32 := Id.run do
  let mut a := mkVtx n
  for _ in [0:m] do
    a := vtxScale a 1.001
  return vtxSum a

@[noinline] public def ownedRead (n : Nat) : Float32 := vtxMax (mkVtx n)

@[noinline] public def mixedTest (n : Nat) : List String :=
  let a := (List.range n).foldl (fun a i =>
    a.push (mixedMk { x := Float32.ofNat i, y := 0, z := 0, u := 0, v := 0 } i.toUInt8 (Int16.ofNat i - 3) (Float.ofNat i / 4))) #[]
  let b := mixedBump a (-2)
  b.toList.map fun m => s!"{m.tag} {m.w} {m.d} {m.on} {m.id} {m.pos.x}"

@[noinline] public def axpyTest (n : Nat) : Float × Float :=
  let xs := (Array.range n).map Float.ofNat
  let ys := Array.replicate n 1.0
  let zs := axpy 0.5 xs ys
  (zs.foldl (· + ·) 0, xs.foldl (· + ·) 0)

@[noinline] public def mkBytes (n : Nat) : ByteArray := Id.run do
  let mut a := ByteArray.empty
  for i in [0:n] do a := a.push i.toUInt8
  return a

@[noinline] public def mkFloats (n : Nat) : FloatArray := Id.run do
  let mut a := FloatArray.emptyWithCapacity n
  for i in [0:n] do a := a.push i.toFloat
  return a

@[extern "str_len_lean", c_ffi str_len] public opaque strLen (s : @& String) : UInt32
@[extern "str_sum_lean", c_ffi str_sum] public opaque strSum (s : String) (n : USize) : UInt32
@[extern "vtx_load_lean", c_ffi vtx_load] public opaque vtxLoad (seed : Float32) : IO Vtx
@[extern "vtx_peek_lean", c_ffi vtx_peek] public opaque vtxPeek (seed : Float32) : BaseIO Vtx
@[extern "bytes_tick_lean", c_ffi bytes_tick] public opaque bytesTick (bs : ByteArray) : BaseIO ByteArray
@[extern "ref_sum_lean", c_ffi ref_sum] public opaque refSum (v : Leaner.CRef Vtx) (n : UInt32) : Float32
@[extern "ref_sum1_lean", c_ffi ref_sum] public opaque refSum1 (v : Leaner.CRef Float32) (n : UInt32) : Float32
@[extern "ref_i_lean", c_ffi ref_i] public opaque refI (v : Leaner.CRef Int16) : Int32
@[extern "nolen_sum_lean", c_ffi nolen_sum] public opaque nolenSum (xs : @& Leaner.UnsafePtr (Array Vtx)) (n : USize) : Float32
@[extern "nolen_fill_lean", c_ffi nolen_fill] public opaque nolenFill (bs : Leaner.UnsafePtr ByteArray) (n : USize) (k : UInt8) : ByteArray
@[extern "out_div_lean", c_ffi out_div] public opaque outDiv (a b : UInt32) (q : Leaner.COut UInt32) : Bool × UInt32
@[extern "out_vtx_lean", c_ffi out_vtx] public opaque outVtx (v : Leaner.COut Vtx) (k : Float32) : Vtx
@[extern "out_two_lean", c_ffi out_two] public opaque outTwo (x : Int16) (lo : Leaner.COut Int8) (hi : Leaner.COut Float) : IO (UInt32 × Int8 × Float)
@[c_layout] public structure Buf where
  p : Leaner.CPtr
  n : UInt32
@[extern "buf_new_lean", c_ffi buf_new] public opaque bufNew (n : UInt32) : IO Buf
@[extern "buf_get_lean", c_ffi buf_get] public opaque bufGet (p : Leaner.CPtr) (i : UInt32) : BaseIO UInt32
@[extern "buf_free_lean", c_ffi buf_free] public opaque bufFree (b : Buf) : IO Unit

@[noinline] public def ptrTest (n : Nat) : IO Unit := do
  let s := "héllo\x00wörld"
  IO.println s!"str {strLen s} {strLen ""} {strSum s s.utf8ByteSize.toUSize} {strSum (String.ofList (List.replicate n 'a')) n.toUSize}"
  let v ← vtxLoad 2
  let w ← vtxPeek 3
  IO.println s!"struct {v.x} {v.v} {w.y} {w.u}"
  let b ← bytesTick (mkBytes n)
  IO.println s!"bytesTick {b.data.toList}"
  IO.println s!"ref {refSum v 5} {refSum1 w.z 1} {refI (-7)}"
  let a := mkVtx n
  IO.println s!"nolen {nolenSum a 2} {(nolenFill (mkBytes n) 3 9).data.toList} {a.size}"
  let (ok, q) := outDiv 17 5 0
  let (ok0, q0) := outDiv 17 0 99
  let o := outVtx v 10
  let (r, lo, hi) ← outTwo (-3) 4 0.5
  IO.println s!"out {ok} {q} {ok0} {q0} {o.x} {o.v} {v.x} {r} {lo} {hi}"
  let h ← bufNew 4
  let x ← bufGet h.p 3
  IO.println s!"buf {h.n} {x} {h.p.addr != 0}"
  bufFree h

@[noinline] public def ioTest (n : Nat) : IO Unit := do
  let acc := mkBytes n
  let b := bytesXor acc 0xff
  IO.println s!"bytes {b.data.toList} {acc.data.toList}"
  IO.println s!"bytes unique {(bytesXor (bytesXor (mkBytes n) 1) 1).data.toList}"
  IO.println s!"fsum {f64sSum (mkFloats n)}"
  let t1 ← tick ()
  note 7
  let t2 ← tick ()
  let p ← peek 3
  IO.println s!"tick {t1} {t2} {p}"

public def main : IO Unit := do
  ioTest 5
  ptrTest 5
  IO.println s!"layout errors {layoutErrors 0}"
  let (s, same) := scaleUnique 1000 2
  IO.println s!"scaleUnique {s}"
  IO.eprintln s!"inplace unique {same}"
  let a := mkVtx 100
  let (s1, s2, same2) := scaleShared a 3
  IO.println s!"scaleShared {s1} {s2} {vtxSum a}"
  IO.eprintln s!"inplace shared {same2}"
  IO.println s!"frames {frames 64 1000}"
  for l in mixedTest 6 do IO.println s!"mixed {l}"
  IO.println s!"axpy {axpyTest 1000}"
  IO.println s!"max {ownedRead 50}"
  IO.println s!"lean-side {vtxSum (vtxScale (mkVtx 10) 0.5)} {(mixedMk default 7 (-1) 2.5).d} {vtxMax (mkVtx 9)}"
