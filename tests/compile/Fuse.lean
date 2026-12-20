import Leaner.Annot.Expect
@[extern "hpl_live_blocks"] opaque liveBlocks : IO Nat

@[noinline, expect decl,
  c "^/\\* hpl: " under "-Z enable=wf-strict",
  c "^/\\* hpl: " under "-Z enable=wf-strict -Z no-unbox"] def mapSum (xs : Array UInt64) (k : UInt64) : UInt64 := (xs.map (· * k)).foldl (· + ·) 0
@[noinline, expect decl] def mapFloat (xs : Array Float) (s : Float) : Float := (xs.map (· * s + 1)).foldl (· + ·) 0
@[noinline, expect decl] def mapNat (xs : Array Nat) : Nat := (xs.map (· * 3 + 2^64)).foldl (· + ·) 0
@[noinline, expect decl] def filtSum (xs : Array UInt64) (k : UInt64) : UInt64 := (xs.filter (· % k == 0)).foldl (· + ·) 0
@[noinline, expect decl] def filtCount (xs : Array UInt64) (k : UInt64) : Nat := (xs.filter (· % k == 0)).size
@[noinline, expect decl] def sizeTwice (xs : Array UInt64) : Nat × UInt64 := let ys := xs.filter (· % 3 == 0); (ys.size, ys.foldl (· + ·) 0)
@[noinline, expect decl] def zipIn (h : Array Float) (ys : Array UInt64) : Array Float := Array.zipWith (fun a y => a * 0.5 + y.toFloat) h ys
@[noinline, expect decl] def zipKeep (h : Array Float) (ys : Array UInt64) : Float × Float × Nat :=
  let r := zipIn h ys; (r.foldl (· + ·) 0, h.foldl (· + ·) 0, r.size)
@[noinline, expect decl] def zipSelf (a : Array UInt64) : Array UInt64 := Array.zipWith (· * 3 + ·) a a
@[noinline, expect decl] def dot (xs ys : Array Float) : Float := (Array.zipWith (· * ·) xs ys).foldl (· + ·) 0
@[noinline, expect decl] def keepIn (xs : Array UInt64) : UInt64 × Nat := ((xs.map (· + 1)).foldl (· + ·) 0, xs.size)
@[noinline, expect decl] def chain (xs : Array UInt64) : UInt64 := ((xs.filter (· % 2 == 0)).map (· * 3)).foldl (· + ·) 0
@[noinline, expect decl] def chain2 (xs : Array UInt64) : UInt64 := ((xs.map (· * 3)).filter (· % 2 == 0)).foldl (· + ·) 0
@[noinline, expect decl] def chain3 (xs : Array Float) : Float := ((xs.map (· + 1)).map (· * 2)).foldl (fun a x => a * 0.5 + x) 0
structure FQ where
  a : UInt64
  d : Bool
@[noinline, expect decl] def stepTest (xs : Array UInt64) (k : UInt64) : UInt64 :=
  ((xs.filter (· % 3 != 0)).map (· * ((#[(⟨k, true⟩ : FQ)] : Array FQ).foldl (fun (s : UInt64) (q : FQ) => s + q.a + q.d.toUInt64) 0))).foldl (· + ·) 0
@[noinline, expect decl] def countBig (xs : Array UInt64) (t : UInt64) : Nat := (xs.map (· * 2)).foldl (fun n x => if x > t then n + 1 else n) 0

def scaled (xs : Array Float) (s : Float) : Array Float := xs.map (· * s)
def total (xs : Array Float) : Float := xs.foldl (· + ·) 0
@[noinline, expect decl] def across (xs : Array Float) (s : Float) : Float := total (scaled xs s)
def build (n : Nat) : Array Float := Id.run do
  let mut acc := #[]
  for i in [0:n] do
    acc := acc.push (i.toFloat * 0.5)
  return acc
@[noinline, expect decl] def buildSum (n : Nat) : Float := total (build n)
def fbuild (n : Nat) : FloatArray := Id.run do
  let mut acc := FloatArray.emptyWithCapacity n
  for i in [0:n] do
    acc := acc.push (i.toFloat * 0.25)
  return acc
@[noinline, expect decl] def fbuildSum (n : Nat) : Float := (fbuild n).foldl (· + ·) 0
def bbuild (n : Nat) : ByteArray := Id.run do
  let mut acc := ByteArray.emptyWithCapacity n
  for i in [0:n] do
    acc := acc.push (i.toUInt8 * 7)
  return acc
@[noinline, expect decl] def bbuildSum (n : Nat) : UInt64 := (bbuild n).foldl (fun s b => s + b.toUInt64) 0

@[noinline, expect decl] def panicky (xs : Array Nat) (t : Array Nat) : Nat := (xs.map (fun i => t[i]! + 1)).foldl (· + ·) 0
@[noinline] def bitG (a b : Bool) : Bool := if a && b then panic! "bitG" else a || b
@[noinline, expect decl] def bitCount (xs : Array Nat) (f : Bool → Bool → Bool) : Nat := (xs.map (fun x => Nat.bitwise f x 3)).foldl (fun n _ => n + 1) 0
@[noinline, expect decl] def bitLam (xs : Array UInt64) (k : UInt64) : UInt64 :=
  (xs.map (fun (lv : UInt64) => Nat.bitwise (fun ba bb => if ba && !bb && lv % 3 == k % 3 then panic! s!"pb {lv}" else ba || bb) lv.toNat 3)).foldl (fun (c : UInt64) _ => c + 1) 0

@[noinline, expect decl] def twice (xs : Array UInt64) : UInt64 × Nat := let ys := xs.map (· + 1); (ys.foldl (· + ·) 0, ys.size)
@[noinline, expect decl] def part (xs : Array UInt64) : UInt64 := (xs.map (· + 1)).foldl (· + ·) 0 1 3
@[noinline, expect decl] def viaFn (f : UInt64 → UInt64 → UInt64) (xs : Array UInt64) : UInt64 := (xs.map (· + 1)).foldl f 0
@[noinline, expect decl] def viaFnP (f : Nat → Nat → Nat) (xs t : Array Nat) : Nat := (xs.map (fun i => t[i]!)).foldl f 0

@[noinline, expect decl] def rangeMap (n : Nat) (k : UInt64) : UInt64 := ((Array.range n).map (·.toUInt64 * k)).foldl (· + ·) 0
@[noinline, expect decl] def rangeFold (n : Nat) : Nat := (Array.range n).foldl (fun a i => a * 3 + i) (2^64)
@[noinline, expect decl] def rangeDot (n : Nat) (v : Array Float) (i : Nat) : Float :=
  (Array.zipWith (· * ·) ((Array.range n).map fun j => 1.0 / ((i + j) * (i + j + 1) / 2 + i + 1).toFloat) v).foldl (· + ·) 0
@[noinline, expect decl] def rangeRows (v : Array Float) : Array Float := (Array.range v.size).map fun i => rangeDot (v.size + 2) v i
@[noinline, expect decl] def mapZip (xs v : Array UInt64) : UInt64 := (Array.zipWith (· ^^^ ·) (xs.map (· * 3)) v).foldl (· + ·) 0
@[noinline, expect decl] def rangePanic (n : Nat) (t v : Array Nat) : Nat := (Array.zipWith (· + ·) ((Array.range n).map fun j => t[j]! + 1) v).foldl (· + ·) 0
@[noinline, expect decl] def rangeTwice (n : Nat) : Nat × Nat := let r := Array.range n; (r.foldl (· + ·) 0, r.getD 2 7)

@[noinline, expect decl] def repSum (n : Nat) (x : Float) : Float := (List.replicate n x).foldl (· + ·) 0
@[noinline, expect decl] def repPush (n : Nat) : FloatArray := (List.replicate n 0.5).foldl FloatArray.push (FloatArray.emptyWithCapacity n)
@[noinline, expect decl] def repZero (n : Nat) : FloatArray := (List.replicate n 0.0).foldl FloatArray.push (FloatArray.emptyWithCapacity n)
@[noinline, expect decl] def repNegZero (n : Nat) : FloatArray := (List.replicate n (-0.0)).foldl FloatArray.push (FloatArray.emptyWithCapacity n)
@[noinline, expect decl] def repOn (a : FloatArray) (n : Nat) : FloatArray := (List.replicate n 0.25).foldl FloatArray.push a
def faBits (a : FloatArray) : UInt64 := a.data.foldl (fun h x => h * 31 + x.toBits) a.size.toUInt64
@[noinline, expect decl] def repShared (n : Nat) : FloatArray × FloatArray :=
  let e := FloatArray.emptyWithCapacity n; (e.push 1.5, (List.replicate n 0.0).foldl FloatArray.push e)
def faBits2 (p : FloatArray × FloatArray) : UInt64 := faBits p.1 * 7 + faBits p.2
@[noinline, expect decl] def repCount (n : Nat) (k : UInt64) : UInt64 := (List.replicate n k).foldl (fun a b => a * 3 + b) 7
@[noinline, expect decl] def repTwice (n : Nat) : Float × Nat := let l := List.replicate n 2.0; (l.foldl (· + ·) 0, l.length)

def staleLoop (acc : Array Nat) (c d : Bool) : Nat → Array Nat
  | 0 => acc
  | i + 1 => Id.run do
    let mut k := i
    if c then
      let a := acc.push i
      if d then return staleLoop a c d i
      if i == 7 then return staleLoop (a.push 1) c d i
      k := i + 1
    return staleLoop (if k > 3 then acc else acc.push k) c d i
@[noinline, expect decl] def staleJp (n : Nat) (c d : Bool) : Nat := (staleLoop #[] c d n).foldl (· + ·) 0

@[expect flags "--runtime" "lean", run,
  c "___hpl__fuse__[0-9]+" in "mapSum\\._hpl$",
  noc "lean_array_push|lean_mk_empty_array|_push\\(|_mk_empty\\(|_box\\(x|spec__[0-9]+(___redArg)?\\(" in "mapSum\\._hpl$",
  c "___hpl__fuse__[0-9]+" in "mapFloat\\._hpl$",
  noc "lean_array_push|lean_mk_empty_array|_push\\(|_mk_empty\\(|_box\\(x|spec__[0-9]+(___redArg)?\\(" in "mapFloat\\._hpl$",
  c "___hpl__fuse__[0-9]+" in "mapNat$",
  noc "lean_array_push|lean_mk_empty_array|_push\\(|_mk_empty\\(|_box\\(x|spec__[0-9]+(___redArg)?\\(" in "mapNat$",
  c "___hpl__fuse__[0-9]+" in "filtSum\\._hpl$",
  noc "lean_array_push|lean_mk_empty_array|_push\\(|_mk_empty\\(|_box\\(x|spec__[0-9]+(___redArg)?\\(" in "filtSum\\._hpl$",
  c "___hpl__fuse__[0-9]+" in "filtCount\\._hpl$",
  noc "lean_array_push|lean_mk_empty_array|_push\\(|_mk_empty\\(|_box\\(x|spec__[0-9]+(___redArg)?\\(" in "filtCount\\._hpl$",
  c "___hpl__fuse__[0-9]+" in "dot\\._hpl$",
  noc "lean_array_push|lean_mk_empty_array|_push\\(|_mk_empty\\(|_box\\(x|spec__[0-9]+(___redArg)?\\(" in "dot\\._hpl$",
  c "___hpl__fuse__[0-9]+" in "keepIn\\._hpl$",
  noc "lean_array_push|lean_mk_empty_array|_push\\(|_mk_empty\\(|_box\\(x|spec__[0-9]+(___redArg)?\\(" in "keepIn\\._hpl$",
  c "___hpl__fuse__[0-9]+" in "chain\\._hpl$",
  noc "lean_array_push|lean_mk_empty_array|_push\\(|_mk_empty\\(|_box\\(x|spec__[0-9]+(___redArg)?\\(" in "chain\\._hpl$",
  c "___hpl__fuse__[0-9]+" in "chain2\\._hpl$",
  noc "lean_array_push|lean_mk_empty_array|_push\\(|_mk_empty\\(|_box\\(x|spec__[0-9]+(___redArg)?\\(" in "chain2\\._hpl$",
  c "___hpl__fuse__[0-9]+" in "chain3\\._hpl$",
  noc "lean_array_push|lean_mk_empty_array|_push\\(|_mk_empty\\(|_box\\(x|spec__[0-9]+(___redArg)?\\(" in "chain3\\._hpl$",
  c "___hpl__fuse__[0-9]+" in "countBig\\._hpl$",
  noc "lean_array_push|lean_mk_empty_array|_push\\(|_mk_empty\\(|_box\\(x|spec__[0-9]+(___redArg)?\\(" in "countBig\\._hpl$",
  c "___hpl__fuse__[0-9]+" in "across\\._hpl$",
  noc "lean_array_push|lean_mk_empty_array|_push\\(|_mk_empty\\(|_box\\(x|spec__[0-9]+(___redArg)?\\(" in "across\\._hpl$",
  c "___hpl__fuse__[0-9]+" in "buildSum$",
  noc "lean_array_push|lean_mk_empty_array|_push\\(|_mk_empty\\(|_box\\(x|spec__[0-9]+(___redArg)?\\(" in "buildSum$",
  c "___hpl__fuse__[0-9]+" in "fbuildSum$",
  noc "lean_array_push|lean_mk_empty_array|_push\\(|_mk_empty\\(|_box\\(x|spec__[0-9]+(___redArg)?\\(" in "fbuildSum$",
  c "___hpl__fuse__[0-9]+" in "bbuildSum$",
  noc "lean_array_push|lean_mk_empty_array|_push\\(|_mk_empty\\(|_box\\(x|spec__[0-9]+(___redArg)?\\(" in "bbuildSum$",
  c "___hpl__fuse__[0-9]+" in "panicky$",
  noc "lean_array_push|lean_mk_empty_array|_push\\(|_mk_empty\\(|_box\\(x|spec__[0-9]+(___redArg)?\\(" in "panicky$",
  c "___hpl__fuse__[0-9]+" in "rangeMap$",
  noc "lean_array_push|lean_mk_empty_array|_push\\(|_mk_empty\\(|_box\\(x|spec__[0-9]+(___redArg)?\\(" in "rangeMap$",
  c "___hpl__fuse__[0-9]+" in "rangeFold$",
  noc "lean_array_push|lean_mk_empty_array|_push\\(|_mk_empty\\(|_box\\(x|spec__[0-9]+(___redArg)?\\(" in "rangeFold$",
  c "___hpl__fuse__[0-9]+" in "rangeDot\\._hpl$",
  noc "lean_array_push|lean_mk_empty_array|_push\\(|_mk_empty\\(|_box\\(x|spec__[0-9]+(___redArg)?\\(" in "rangeDot\\._hpl$",
  c "___hpl__fuse__[0-9]+" in "mapZip\\._hpl$",
  noc "lean_array_push|lean_mk_empty_array|_push\\(|_mk_empty\\(|_box\\(x|spec__[0-9]+(___redArg)?\\(" in "mapZip\\._hpl$",
  c "___hpl__zip" in "zipIn\\._hpl$",
  noc "lean_array_push|lean_mk_empty_array|_push\\(|_mk_empty\\(" in "zipIn\\._hpl$",
  c "___hpl__zip" in "zipSelf\\._hpl$",
  noc "lean_array_push|lean_mk_empty_array|_push\\(|_mk_empty\\(" in "zipSelf\\._hpl$",
  c "(hpl_a[0-9]+)_uget\\(x_0, (x_[0-9]+)\\)" "…" "hpl_a[0-9]+_uget\\(x_1, \\2\\)" "…" "\\1_u?set_u\\(x_0, \\2," in "^Array\\.zipWithMAux\\._at_\\.zipIn\\.spec_0\\._hpl_zip\\._hpl_fast$",
  noc "_set_bang|_excl\\(|lean_is_exclusive" in "^Array\\.zipWithMAux\\._at_\\.zipIn\\.spec_0\\._hpl_zip\\._hpl_fast$",
  c "lean_is_exclusive\\(x_0\\)" in "^Array\\.zipWithMAux\\._at_\\.zipIn\\.spec_0\\._hpl_zip$",
  c "___hpl__fuse__[0-9]+___hpl__loop\\(",
  c "= hpl_l_Array_ofFn_go___redArg___hpl__lib_k[0-9a-f]+___hpl__cp__[0-9]+(___hpl__f[0-9a-f]+)?(___hpl_in_tests_compile_Fuse)?(___hpl_u)?\\(x" from "generated by hpl" × 2,
  c "= hpl_l_Array_ofFn_go___redArg___hpl__lib_k[0-9a-f]+___hpl__cp__[0-9]+(___hpl__f[0-9a-f]+)?(___hpl_in_tests_compile_Fuse)?(___hpl_u)?\\(x" in "rangePanic$",
  c "= hpl_l_Array_ofFn_go___redArg___hpl__lib_k[0-9a-f]+___hpl__cp__[0-9]+(___hpl__f[0-9a-f]+)?(___hpl_in_tests_compile_Fuse)?(___hpl_u)?\\(x" in "rangeTwice(\\._hpl)?$",
  herr "^fuse\trangeRows(\\._hpl_r)?\t[^\t]*\tArray\\.ofFn\\.go[^\t]*\t[^\t]*rangeRows\\.spec_0[^\t]*\tfused\t[^\t]*_hpl_fuse_[0-9]+\tcounted up from its bound$" under "--explain",
  c "lean_float_mul\\(" in "^Array\\.ofFn\\.go\\._redArg\\._hpl_lib\\.k[0-9a-f]+\\._hpl_cp_[0-9]+\\._hpl_fuse_[0-9]+\\._hpl_fuse_[0-9]+\\._hpl_fast(\\._hpl_f[0-9a-f]+)?$",
  noc "lean_nat_|float_of_nat|_push(_u)?\\(|lean_array_" in "^Array\\.ofFn\\.go\\._redArg\\._hpl_lib\\.k[0-9a-f]+\\._hpl_cp_[0-9]+\\._hpl_fuse_[0-9]+\\._hpl_fuse_[0-9]+\\._hpl_fast(\\._hpl_f[0-9a-f]+)?$",
  c "___hpl__fuse__[0-9]+" in "stepTest\\._hpl$",
  c "___hpl__fuse__[0-9]+" in "viaFn\\._hpl$",
  noc "___hpl__fuse__[0-9]+" in "twice\\._hpl$",
  c "mapMUnsafe_map___at___00[A-Za-z0-9_]*spec__[0-9]+(___hpl__r)?(___hpl__slow)?(__[0-9a-f]+)?\\(|(^|[^_])(lean_array|hpl_a[0-9]+)_uset(_u)?\\(" in "twice\\._hpl$",
  noc "___hpl__fuse__[0-9]+" in "part\\._hpl$",
  c "mapMUnsafe_map___at___00[A-Za-z0-9_]*spec__[0-9]+(___hpl__r)?(___hpl__slow)?(__[0-9a-f]+)?\\(|(^|[^_])(lean_array|hpl_a[0-9]+)_uset(_u)?\\(" in "part\\._hpl$",
  noc "___hpl__fuse__[0-9]+" in "viaFnP$",
  c "^(x_[0-9]+) = .*Array_mapMUnsafe_map[A-Za-z0-9_]*\\(x_" "…" "Array_foldlMUnsafe_fold[A-Za-z0-9_]*\\(x_0, \\1," in "^viaFnP$",
  c "___hpl__fwd___hpl__fuse__[0-9]+" in "repSum$",
  noc "replicateTR(_loop)?___redArg(___hpl__lib)?\\(" in "repSum$",
  c "___hpl__fwd___hpl__fuse__[0-9]+" in "repOn$",
  noc "replicateTR(_loop)?___redArg(___hpl__lib)?\\(" in "repOn$",
  c "___hpl__fwd___hpl__fuse__[0-9]+" in "repCount$",
  noc "replicateTR(_loop)?___redArg(___hpl__lib)?\\(" in "repCount$",
  c "hpl_fa_fill\\(" in "repPush$",
  noc "___hpl__fwd__|replicateTR|_push\\(" in "repPush$",
  c "hpl_fa_fill\\(" in "repZero$",
  noc "___hpl__fwd__|replicateTR|_push\\(" in "repZero$",
  c "hpl_fa_fill\\(" in "repNegZero$",
  noc "___hpl__fwd__|replicateTR|_push\\(" in "repNegZero$",
  c "hpl_fa_fill\\(" in "repShared(\\._hpl)?$",
  noc "___hpl__fwd__|replicateTR" in "repShared(\\._hpl)?$",
  c "replicateTR" in "repTwice\\._hpl$",
  noc "_hpl_(fuse|rep)" under "-Z disable=fuse",
  variant "-Z" "disable=native,namerules",
  noc "hpl_(slice_is_nat|slice_to_nat|split_on_aux|float_of_nat|ba_push|fa_push|fa_fill|string_of_array|arr_extract|arr_reverse|arr_append|arr_cat|arr_revpre|arr_rotl)\\((x_|NULL)|___hpl__(rep|cnte?)__" under "-Z disable=native,namerules"]
def main (args : List String) : IO UInt32 := do
  let z := args.length
  let u : Array UInt64 := (Array.range (40 + z)).map (·.toUInt64 * 2654435761)
  let f : Array Float := (Array.range (33 + z)).map (·.toFloat * 0.37)
  let e : Array UInt64 := #[]
  let round (_ : Unit) : IO Unit := do
    IO.println s!"mapSum {mapSum u 3} {mapSum e 3} {mapSum #[7] 5}"
    IO.println s!"mapFloat {(mapFloat f 1.5).toBits} {(mapFloat #[] 2).toBits}"
    IO.println s!"mapNat {mapNat #[1, 2, 2^70]} {mapNat #[]}"
    IO.println s!"filtSum {filtSum u 3} {filtSum u 1} {filtSum u 0} {filtSum e 2}"
    IO.println s!"filtCount {filtCount u 3} {filtCount u 1} {filtCount u 0} {filtCount e 2} {sizeTwice u} {sizeTwice e}"
    IO.println s!"zipIn {zipIn (f.map (· + 1)) u} {zipIn (f.map (· + 2)) (u.extract 0 4)} {zipIn (f.extract 0 2) u} {zipIn #[] u} {zipIn f #[]} {zipKeep f u} {zipKeep f (u.extract 0 7)} {zipSelf u} {zipSelf (u.map (· + 1))}"
    IO.println s!"dot {(dot f f).toBits} {(dot f (f.extract 0 5)).toBits} {(dot #[] f).toBits} {(dot (f.extract 0 3) f).toBits}"
    IO.println s!"keepIn {keepIn u} {u[3]!}"
    IO.println s!"chain {chain u} {chain2 u} {(chain3 f).toBits} {chain e} {stepTest u 7} {stepTest e 7}"
    IO.println s!"countBig {countBig u (2^35)} {countBig e 0}"
    IO.println s!"across {(across f 0.5).toBits} {(buildSum (100 + z)).toBits} {(buildSum 0).toBits}"
    IO.println s!"fbuild {(fbuildSum (77 + z)).toBits} {(fbuildSum 0).toBits} {bbuildSum (300 + z)}"
    IO.println s!"panicky {panicky #[0, 1, 9, 2] #[10, 20, 30]}"
    IO.println s!"bitCount {bitCount #[1, 5, 2] bitG} {bitCount #[] bitG} {bitLam #[1, 5, 2, 4, 7] 1} {bitLam #[] 2}"
    IO.println s!"staleJp {staleJp (10 + z) true false} {staleJp (10 + z) true true} {staleJp (10 + z) false false} {staleJp 0 true false}"
    IO.println s!"range {rangeMap (50 + z) 7} {rangeMap z 7} {rangeFold (41 + z)} {rangeFold z} {(rangeDot (33 + z) f 3).toBits} {(rangeDot (5 + z) f 2^40).toBits} {(rangeDot (90 + z) f 0).toBits} {(rangeDot z f 1).toBits} {(rangeDot 9 #[] 1).toBits} {(rangeDot 3 f (2^70 + z)).toBits}"
    IO.println s!"rangeRows {(rangeRows f).map (·.toBits)} {rangeRows #[]} {mapZip u u} {mapZip u (u.extract 0 5)} {mapZip (u.extract 0 5) u} {mapZip e u} {mapZip u e}"
    IO.println s!"rangeKept {rangePanic (4 + z) #[10, 20] #[1, 2, 3]} {rangePanic (4 + z) #[10, 20] #[1]} {rangePanic z #[] #[]} {rangeTwice (10 + z)} {rangeTwice z}"
    IO.println s!"kept {twice u} {part u} {viaFn (· ^^^ ·) u} {viaFnP (· + ·) #[0, 1, 9, 2] #[10, 20, 30]}"
    IO.println s!"rep {(repSum (50 + z) 0.1).toBits} {(repSum 0 0.1).toBits} {(repPush (9 + z)).size} {(repPush 0).size} {faBits (repPush (9 + z))} {faBits (repZero (70 + z))} {faBits (repNegZero (5 + z))} {faBits (repZero 0)} {faBits2 (repShared (6 + z))} {faBits (repOn (repZero (3 + z)) (4 + z))} {repCount (33 + z) 5} {repCount 0 5} {repTwice (4 + z)}"
  round ()
  let before ← liveBlocks
  round ()
  IO.eprintln s!"leak {(← liveBlocks) - before}"
  return 0
