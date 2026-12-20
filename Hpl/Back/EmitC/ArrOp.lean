module

public import Hpl.Spec.C
public import Hpl.Back.C
public import Hpl.Back.EmitC.Conv
import Hpl.Pass.Soa
import Hpl.Front.IRUtil
import Hpl.Back.EmitC.Names
import Hpl.Base.RuntimeNames

public section

open Lean

namespace Hpl.EmitC

open Gen Kit

namespace ArrOp

def grows (p : Ty.ArrPlace) (a : C.Expr) : Option (C.Expr × C.Expr) :=
  let words (k : Nat) : C.Expr × C.Expr :=
    (.bin .gt (.bin .add (pcall .arraySize [a]) (nm k)) (pcall .arrayCapacity [a]), .tbin .mul (pcall .arrayCapacity [a]) (.sizeof "void*"))
  match p with
  | .strided k => some (words k)
  | .ptr => some (words 1)
  | .contig | .planar => some (.bin .ge (pcall .sarraySize [a]) (pcall .sarrayCapacity [a]), .tbin .mul (pcall .sarrayCapacity [a]) (pcall .sarrayElemSize [a]))
  | .fixed _ => none

private def fnO (env : Env) (o : Op) (l : C.Link) (ret : C.Ty) (ps : List (C.Ty × String)) (body : List C.Stmt) (locals : List (C.Ty × String) := []) : C.Top :=
  fnT l ret (env.sym o) ps body locals

private def needsCopy (a : C.Expr) : C.Expr := cl "LEAN_UNLIKELY" [.not (isEx a)]

private def reserve (u : Bool) (cap full growth : C.Expr) (copy : Bool → C.Expr → C.Expr) : C.Stmt :=
  let grow := C.Stmt.when full (.assign "a" (copy false growth))
  if u then grow else
    .ite (needsCopy (vr "a")) (.assign "a" (copy true (.cond full growth cap))) grow

private def appendCapacity (need base : C.Expr) : C.Expr :=
  let doubled := C.Expr.tbin .mul (nm 2) base
  .cond (.bin .lt need doubled) doubled need

private def extractRow (env : Env) (body : List C.Stmt) : C.Top :=
  let n := vr "n"
  let i := vr "i"
  let j := vr "j"
  let bound (x : C.Expr) := C.Expr.cond (.bin .land (isSc x) (.bin .lt (unb x) n)) (unb x) n
  fnO env (.aop .extract false) sinl .obj [(bo, "a"), (bo, "s"), (bo, "e")]
    ([.decl .size "n" (count env.place (vr "a")), .decl .size "i" (bound (vr "s")), .decl .size "j" (bound (vr "e")),
      .decl .size "m" (.cond (.bin .lt i j) (.bin .sub j i) (nm 0))] ++ body ++ [.ret (vr "r")])

private def smallMask (k : Nat) : C.Expr := nm (2 ^ (min k 7) - 1)

private def allSmall (k : Nat) (src : C.Expr) : C.Expr :=
  .bin .eq (.paren (.bin .band (otherE src) (smallMask k))) (smallMask k)

private def copyWords (stride : Option Nat) (src dst len : C.Expr) (offset : Option C.Expr := none) : List C.Stmt :=
  let d := vr "d"
  let w := vr "w"
  let base := cl "lean_array_cptr" [src]
  let copy (idx : C.Expr) := C.Stmt.block [incS (.index w idx), .set (.index d idx) (.index w idx)]
  let rows := match stride with
    | none => forUp "q" .size len (copy (vr "q"))
    | some k =>
      let q := vr "q"
      let loop := C.Stmt.forLoop [.decl .size "q" (nm 0)] (.bin .lt q len) [.assign "q" (.bin .add q (nm k))]
        (forUp "j" .size (nm k) (copy (.bin .add q (vr "j"))))
      if k > 7 then loop else C.Stmt.ite (allSmall k src)
        (cs "memcpy" [d, w, .tbin .mul len (.sizeof "void*")]) loop
  [.decl (.ptr .obj) "d" dst, .decl (.ptr .obj) "w" (offset.elim base (.bin .add base ·)), rows]

private def extractWords (env : Env) (stride : Option Nat) : C.Top :=
  let a := vr "a"
  let r := vr "r"
  let words (x : C.Expr) := stride.elim x fun k => C.Expr.tbin .mul (nm k) x
  let len := vr "len"
  let mask : List C.Stmt := stride.toList.map fun k => .set (otherE r) (.bin .band (otherE a) (smallMask k))
  extractRow env ([.decl .size "len" (words (vr "m")), .decl .obj "r" (cl "lean_alloc_array" [len, len])] ++ mask ++
    copyWords stride a (cl "lean_array_cptr" [r]) len (some (words (vr "i"))))

private def sarrRow (env : Env) (op : Op) : Option C.Top :=
  let e := env.e
  let S := env.sym
  let ce := cTyC e
  let planar := env.place matches .planar
  let masked := env.masked
  let a := vr "a"
  let i := vr "i"
  let j := vr "j"
  let k := vr "k"
  let nV := vr "n"
  let c := vr "c"
  let m := vr "m"
  let cptr (x : C.Expr) : C.Expr := .paren (.cast (.ptr ce) (cl "lean_sarray_cptr" [x]))
  let R (x i : C.Expr) : C.Expr := if planar then cl (S .rd) [x, i] else .index (cptr x) i
  let W (x i : C.Expr) (px : List C.Stmt × C.Expr) (mk : C.Expr) : C.Stmt :=
    seqS px.1 (if planar || masked then hs (S .wr) ([x, i, px.2] ++ (if masked then [mk] else [])) else .set (.index (cptr x) i) px.2)
  let sz (x : C.Expr) : C.Expr := count env.place x
  let CP (shared : Bool) (cap : C.Expr) : C.Expr :=
    if planar then cl (S .cp) [a, sz a, cap, nm (if shared then 1 else 0)]
    else cl (if shared then "lean_copy_sarray_nonlinear" else "lean_copy_sarray") [a, cap]
  let mp : List (C.Ty × String) := if masked then [(.u64, "hpl_m")] else []
  let mk : C.Expr := if masked then vr "hpl_m" else allE
  let cap (x : C.Expr) : C.Expr := pcall .sarrayCapacity [x]
  let setSize (x v : C.Expr) : C.Stmt := .set (.arrow (cl "lean_to_sarray" [x]) "m_size") v
  let truncate (u : Bool) (keep : C.Expr) : List C.Stmt :=
    let cp := cl (S .cp) (if planar then [a, keep, cap a, nm 1] else [a, keep])
    (if u then [] else [.when (needsCopy a) (.ret cp)]) ++ [setSize a keep, .ret a]
  let exclS : C.Stmt := .assign "a" (cl (S .excl) [a])
  let oob (x : C.Expr) : C.Expr := .bin .lor (.not (isSc x)) (.bin .ge (unb x) (sz a))
  let swapBody (x y : C.Expr) : List C.Stmt := [.decl ce "t" (R a x), W a x ([], R a y) allE, W a y ([], vr "t") allE]
  let copyIn : C.Stmt := if planar then forUp "k" .size m (W a (.bin .add nV k) ([], R (vr "b") k) allE)
    else cs "memcpy" [.bin .add (cptr a) nV, cptr (vr "b"), .bin .mul m (.sizeof ce.spell)]
  let nc : List C.Stmt := [.decl .size "n" (sz a), .decl .size "c" (cap a)]
  let nmc : List C.Stmt := [.decl .size "n" (sz a), .decl .size "m" (sz (vr "b")), .decl .size "c" (cap a)]
  let ps := Soa.planes env.wordBytes e
  let plane (base off : C.Expr) (lt : Ty) (x : C.Expr) : C.Expr :=
    .index (.paren (.cast (.ptr (cTyC0 lt)) (.paren (.bin .add base (.tbin .mul (vr "c") off))))) x
  let scalarE := env.scalar
  let inb (x : C.Expr) : C.Expr := cl "LEAN_LIKELY" [.bin .land (isSc x) (.bin .lt (unb x) (sz a))]
  let swapIfOob : C.Expr := .bin .lor (.bin .lor (.bin .lor (.not (isSc i)) (.not (isSc j))) (.bin .ge (unb i) (sz a))) (.bin .ge (unb j) (sz a))
  match op with
  | .rd => if !planar then none else some <| fnO env .rd sinl ce [(bo, "a"), (.size, "i")] (locals := [(ce, "v")])
      ([.decl (.ptr .u8) "p" (cl "lean_sarray_cptr" [a]), .decl .size "c" (cap a)] ++
       ps.map (fun (p, lt, _, off) => .set (ptrE (vr "v") p) (plane (vr "p") (nm off) lt i)) ++ [.ret (vr "v")])
  | .wr =>
    if planar then some <| fnO env .wr sinl .void ([(.obj, "a"), (.size, "i"), (ce, "v")] ++ mp)
      ([.decl (.ptr .u8) "p" (cl "lean_sarray_cptr" [a]), .decl .size "c" (cap a)] ++
       ps.map (fun (p, lt, f, off) =>
         let s : C.Stmt := .set (plane (vr "p") (nm off) lt i) (ptrE (vr "v") p)
         if masked then .when (.bin .band (.bin .shr (vr "hpl_m") (nm f)) (nm 1)) s else s))
    else if !masked then none else match e with
      | .struct _ { fields := fs, .. } => some <| fnO env .wr sinl .void [(.obj, "a"), (.size, "i"), (ce, "v"), (.u64, "hpl_m")]
          ([.decl (.ptr ce) "q" (.bin .add (cptr a) i), .when (.bin .eq (vr "hpl_m") allE) (.block [.set (.deref (vr "q")) (vr "v"), .retVoid])] ++
           fs.zipIdx.map fun (_, f) => .when (.bin .band (.bin .shr (vr "hpl_m") (nm f)) (nm 1)) (.set (.arrow (vr "q") (member e f)) (.member (vr "v") (member e f))))
      | _ => none
  | .cp => if !planar then some <| fnO env .cp sta .obj [(.obj, "a"), (.size, "n")]
      [.decl .size "c" (cap a),
       .when (cl "LEAN_UNLIKELY" [cl "lean_sarray_is_marked_linear" [a]])
         (.block [.assign "a" (cl "lean_copy_sarray_nonlinear" [a, c]), setSize a nV, .ret a]),
       .decl .obj "r" (cl "lean_alloc_sarray" [.sizeof ce.spell, nV, c]),
       cs "memcpy" [cl "lean_sarray_cptr" [vr "r"], cl "lean_sarray_cptr" [a], .tbin .mul nV (.sizeof ce.spell)],
       decS a, .ret (vr "r")]
    else some <| fnO env .cp sta .obj [(.obj, "a"), (.size, "n"), (.size, "nc"), (.int, "nl")]
      ([.decl .size "oc" (cap a), .decl .obj "r" (cl "lean_alloc_sarray" [.sizeof ce.spell, nV, vr "nc"]),
        .decl (.ptr .u8) "s" (cl "lean_sarray_cptr" [a]), .decl (.ptr .u8) "d" (cl "lean_sarray_cptr" [vr "r"])] ++
       ps.map (fun (_, lt, _, off) => cs "memcpy" [.bin .add (vr "d") (.tbin .mul (vr "nc") (nm off)), .bin .add (vr "s") (.tbin .mul (vr "oc") (nm off)), .tbin .mul nV (.sizeof (cTy lt))]) ++
       [.ite (cl "LEAN_UNLIKELY" [.bin .land (vr "nl") (cl "lean_sarray_is_marked_linear" [a])])
          (.block [.decl .obj "t" (cl "lean_copy_sarray_nonlinear" [a, vr "oc"]), .when (cl "lean_sarray_is_marked_linear" [vr "t"]) (cs "lean_sarray_mark_linear_core" [vr "r"]), decS (vr "t")])
          (.block [ifLinear "lean_sarray_is_marked_linear" a (vr "r"), decS a]),
        .ret (vr "r")])
  | .ensure => if !planar then none else some <| fnO env .ensure sinl .obj [(.obj, "a")] [.ret (.cond (isEx a) a (cl (S .cp) [a, sz a, cap a, nm 0]))]
  | .excl => some <| fnO env .excl sinl .obj [(.obj, "a")] [.ret (.cond (isEx a) a (CP true (cap a)))]
  | .aop .size false => some <| fnO env (.aop .size false) sinl .obj [(bo, "a")] [.decl .size "n" (sz a), .unreachableIf (.bin .gt nV (vr "LEAN_MAX_SMALL_NAT")), .ret (bx nV)]
  | .aop .usize false => some <| fnO env (.aop .usize false) sinl .size [(bo, "a")] [.ret (sz a)]
  | .oobD => if scalarE then none else some (.item (.global { scope := .static, attrs := [.tls] } ce (S .oobD) none))
  | .getOob =>
    let pu := Conv.slotted .unbox .copy e (vr "r")
    if scalarE then
      let px := Conv.slotted .box .copy e (vr "def")
      some <| fnO env .getOob { scope := .static, inl := .hint, attrs := [.noinline, .cold] } ce [(ce, "def")]
        (px.1 ++ [.decl .obj "r" (cl "lean_array_get_panic" [px.2])] ++ pu.1 ++ [.decl ce "v" pu.2, decS (vr "r"), .ret (vr "v")])
    else some <| fnO env .getOob { scope := .static, attrs := [.noinline, .cold] } (.ptr (.const ce)) [(bo, "def")]
      ([incS (vr "def"), .decl .obj "r" (cl "lean_array_get_panic" [vr "def"])] ++ pu.1 ++ [.assign (S .oobD) pu.2, decS (vr "r"), .ret (.addr (vr (S .oobD)))])
  | .aop .get! false =>
    if scalarE then some <| fnO env (.aop .get! false) sinl ce [(ce, "def"), (bo, "a"), (bo, "i")] [.when (inb i) (.ret (R a (unb i))), .ret (cl (S .getOob) [vr "def"])]
    else some <| fnO env (.aop .get! false) sinl ce [(bo, "def"), (bo, "a"), (bo, "i")] [.when (inb i) (.ret (R a (unb i))), .ret (.deref (cl (S .getOob) [vr "def"]))]
  | .getBangP => if !scalarE then none else
      some <| fnO env .getBangP sinl ce [(.ptr (.const ce), "def"), (bo, "a"), (bo, "i")] [.when (inb i) (.ret (R a (unb i))), .ret (cl (S .getOob) [.deref (vr "def")])]
  | .aop .get false => some <| fnO env (.aop .get false) sinl ce [(bo, "a"), (bo, "i")] [.ret (R a (unb i))]
  | .aop .uget false => some <| fnO env (.aop .uget false) sinl ce [(bo, "a"), (.size, "i")] [.ret (R a i)]
  | .aop .set! false => some <| fnO env (.aop .set! false) sinl .obj ([(.obj, "a"), (bo, "i"), (ce, "v")] ++ mp)
      [.when (oob i) (.ret (cl "lean_array_set_panic" [a, bx (nm 0)])), exclS, W a (unb i) ([], vr "v") mk, .ret a]
  | .aop .set false => some <| fnO env (.aop .set false) sinl .obj ([(.obj, "a"), (bo, "i"), (ce, "v")] ++ mp) [exclS, W a (unb i) ([], vr "v") mk, .ret a]
  | .aop .uset false => some <| fnO env (.aop .uset false) sinl .obj ([(.obj, "a"), (.size, "i"), (ce, "v")] ++ mp) [exclS, W a i ([], vr "v") mk, .ret a]
  | .aop .push u => some <| fnO env (.aop .push u) sinl .obj [(.obj, "a"), (ce, "v")]
      (nc ++ [reserve u c (.bin .ge nV c) (.cond (.bin .lt nV (nm 4)) (nm 8) (.tbin .mul (nm 2) nV)) CP,
        W a nV ([], vr "v") allE, setSize a (.bin .add nV (nm 1)), .ret a])
  | .aop .pop u => some <| fnO env (.aop .pop u) sinl .obj [(.obj, "a")]
      ([.decl .size "n" (sz a), .when (.bin .eq nV (nm 0)) (.ret a)] ++ truncate u (.bin .sub nV (nm 1)))
  | .aop .swap false => some <| fnO env (.aop .swap false) sinl .obj [(.obj, "a"), (bo, "i"), (bo, "j")] ([exclS, .decl .size "x" (unb i), .decl .size "y" (unb j)] ++ swapBody (vr "x") (vr "y") ++ [.ret a])
  | .aop .swapIfInBounds false => some <| fnO env (.aop .swapIfInBounds false) sinl .obj [(.obj, "a"), (bo, "i"), (bo, "j")]
      [.when swapIfOob (.ret a), .ret (cl (S (.aop .swap false)) [a, i, j])]
  | .aop .set true => some <| fnO env (.aop .set true) sinl .obj ([(.obj, "a"), (bo, "i"), (ce, "v")] ++ mp) [W a (unb i) ([], vr "v") mk, .ret a]
  | .aop .uset true => some <| fnO env (.aop .uset true) sinl .obj ([(.obj, "a"), (.size, "i"), (ce, "v")] ++ mp) [W a i ([], vr "v") mk, .ret a]
  | .aop .set! true => some <| fnO env (.aop .set! true) sinl .obj ([(.obj, "a"), (bo, "i"), (ce, "v")] ++ mp)
      [.when (oob i) (.ret (cl "lean_array_set_panic" [a, bx (nm 0)])), W a (unb i) ([], vr "v") mk, .ret a]
  | .aop .swap true => some <| fnO env (.aop .swap true) sinl .obj [(.obj, "a"), (bo, "i"), (bo, "j")] ([.decl .size "x" (unb i), .decl .size "y" (unb j)] ++ swapBody (vr "x") (vr "y") ++ [.ret a])
  | .uswap true => some <| fnO env (.uswap true) sinl .obj [(.obj, "a"), (.size, "x"), (.size, "y")] (swapBody (vr "x") (vr "y") ++ [.ret a])
  | .uswap false => some <| fnO env (.uswap false) sinl .obj [(.obj, "a"), (.size, "x"), (.size, "y")] [.ret (cl (S (.uswap true)) [cl (S .excl) [a], vr "x", vr "y"])]
  | .aop .swapIfInBounds true => some <| fnO env (.aop .swapIfInBounds true) sinl .obj [(.obj, "a"), (bo, "i"), (bo, "j")]
      [.when swapIfOob (.ret a), .ret (cl (S (.aop .swap true)) [a, i, j])]
  | .aop .append u =>
    let need := C.Expr.bin .add nV m
    some <| fnO env (.aop .append u) sinl .obj [(.obj, "a"), (bo, "b")]
      (nmc ++ [.when (.bin .eq m (nm 0)) (.ret a),
        reserve u c (.bin .lt c need) (appendCapacity need c) CP,
        copyIn, setSize a need, .ret a])
  | .aop .replicate false => some <| fnO env (.aop .replicate false) sinl .obj [(bo, "c"), (ce, "v")]
      [.when (.not (isSc c)) (cs "lean_internal_panic_out_of_memory" []), .decl .size "n" (unb c), .decl .obj "a" (cl "lean_alloc_sarray" [.sizeof ce.spell, nV, nV]),
       forUp "k" .size nV (W a k ([], vr "v") allE), .ret a]
  | .aop .mkEmpty false => some <| fnO env (.aop .mkEmpty false) sinl .obj [(bo, "c")]
      [.when (.not (isSc c)) (cs "lean_internal_panic_out_of_memory" []), .ret (cl "lean_alloc_sarray" [.sizeof ce.spell, nm 0, .cond (unb c) (unb c) (nm 8)])]
  | .aop .shrink false => some <| fnO env (.aop .shrink false) sinl .obj [(.obj, "a"), (bo, "k")]
      ([.when (.bin .lor (.not (isSc k)) (.bin .ge (unb k) (sz a))) (.ret a)] ++ truncate false (unb k))
  | .aop .extract false => some <| extractRow env
      [.decl .obj "r" (cl "lean_alloc_sarray" [.sizeof ce.spell, m, .cond m m (nm 8)]),
       forUp "q" .size m (W (vr "r") (vr "q") ([], R a (.bin .add i (vr "q"))) allE)]
  | .aop .reverse false => some <| fnO env (.aop .reverse false) sinl .obj [(.obj, "a")]
      [.decl .size "n" (sz a), .when (.bin .lt nV (nm 2)) (.ret a), exclS, .decl .size "j" (.bin .sub nV (nm 1)),
       .forLoop [.decl .size "i" (nm 0)] (.bin .lt i j) [.assign "i" (.bin .add i (nm 1)), .assign "j" (.bin .sub j (nm 1))] (.block (swapBody i j)),
       .ret a]
  | _ => none

private def stridedRow (env : Env) (k : Nat) (op : Op) : Option C.Top :=
  let e := env.e
  let S := env.sym
  let ce := cTyC e
  let ps := refPaths (vr "v") e
  let K := nm k
  let a := vr "a"
  let i := vr "i"
  let j := vr "j"
  let o := vr "o"
  let r := vr "r"
  let s := vr "s"
  let m := vr "m"
  let nV := vr "n"
  let hm := vr "hpl_m"
  let tops : List Nat := match e with
    | .struct _ { fields := fs, .. } => fs.zipIdx.flatMap fun ((_, ft), i) => (refPaths (.member (vr "v") s!"f{i}") ft).map fun _ => i
    | _ => []
  let incs := ps.map incS
  let decs := ps.map decS
  let aSize : C.Expr := pcall .arraySize [a]
  let wE (base idx : C.Expr) : C.Expr := .bin .add (cl "lean_array_cptr" [base]) (.tbin .mul K idx)
  let wDecl (idx : C.Expr) : C.Stmt := .decl (.ptr .obj) "w" (wE a idx)
  let oobL (z : C.Expr) : List C.Expr := [.not (isSc z), .bin .ge (unb z) (count env.place a)]
  let oob (z : C.Expr) : C.Expr := lors (oobL z)
  let full := smallMask k
  let nsc := match (ps.zipIdx.filter (·.2 < 7)).map (fun (p, j) => C.Expr.paren (.bin .shl (.paren (.bin .band (.compl (.cast .size p)) (nm 1))) (nm j))) with
    | [] => nm 0
    | t :: ts => ts.foldl (.bin .bor) t
  let big (z : C.Expr) : C.Stmt := .when (.bin .lor (.not (isSc z)) (.bin .gt (unb z) (.bin .div (vr "SIZE_MAX") (nm (8 * k))))) (cs "lean_internal_panic_out_of_memory" [])
  let setM (v : C.Expr) : C.Stmt := .set (.arrow (cl "lean_to_array" [a]) "m_size") v
  let exA : C.Expr := cl (S .excl) [a]
  let cap := pcall .arrayCapacity [a]
  let cp (shared : Bool) (nc : C.Expr) : C.Expr :=
    if shared then cl (S .cp) [a, s, nc] else cl (S .grow) [a, nc]
  let trimTail (keep : C.Expr) : List C.Stmt :=
    let release := C.Stmt.forLoop [.decl .size "j" keep] (.bin .lt j s) [.assign "j" (.bin .add j (nm 1))]
      (decS (.index (cl "lean_array_cptr" [a]) j))
    [setM keep, if k > 7 then release else .when (.not (.paren (allSmall k a))) release]
  let truncate (u : Bool) (keep : C.Expr) : List C.Stmt :=
    (if u then [] else [.when (needsCopy a) (.ret (cl (S .cp) [a, keep, cap]))]) ++ trimTail keep ++ [.ret a]
  let mp : List (C.Ty × String) := if env.masked then [(.u64, "hpl_m")] else []
  let mA : List C.Expr := if env.masked then [hm] else []
  let vP : List (C.Ty × String) := [(.obj, "a"), (bo, "i"), (ce, "v")] ++ mp
  let vPs : List (C.Ty × String) := [(.obj, "a"), (.size, "i"), (ce, "v")] ++ mp
  let panicR : C.Stmt := .when (oob i) (.block (decs ++ [.ret (cl "lean_array_set_panic" [a, bx (nm 0)])]))
  let uset_u := S (.aop .uset true)
  match op with
  | .ld => some <| fnO env .ld sinl ce [(bo, "a"), (.size, "i")] (locals := [(ce, "v")])
      ([wDecl i] ++ ps.zipIdx.map (fun (p, j) => .set p (.index (vr "w") (nm j))) ++ [.ret (vr "v")])
  | .init => some <| fnO env .init sinl .void [(.obj, "a"), (.size, "i"), (ce, "v")]
      ([wDecl i] ++ ps.zipIdx.map (fun (p, j) => .set (.index (vr "w") (nm j)) p) ++
       [.decl .uint "ns" nsc, .when (cl "LEAN_UNLIKELY" [vr "ns"]) (opEq .band (otherE a) (.compl (vr "ns")))])
  | .st => some <| fnO env .st sinl .void vPs (locals := [(.obj, "o")])
      ([wDecl i] ++ ps.zipIdx.map fun (p, j) =>
        let s : C.Stmt := .block ([.assign "o" (.index (vr "w") (nm j)), .set (.index (vr "w") (nm j)) p] ++
            (if j < 7 then [.when (.not (isSc p)) (opEq .band (otherE a) (.compl (.lit (.decU (2 ^ j)))))] else []) ++ [decS o])
        if env.masked then .ite (.bin .band (.bin .shr hm (nm (tops.getD j 0))) (nm 1)) s (decS p) else s)
  | .grow => some <| fnO env .grow sta .obj [(.obj, "a"), (.size, "nc")]
      [.decl .size "s" aSize, .decl .obj "r" (cl "lean_alloc_array" [s, vr "nc"]),
       cs "memcpy" [cl "lean_array_cptr" [r], cl "lean_array_cptr" [a], .tbin .mul s (.sizeof "void*")],
       opEq .bor (otherE r) (.bin .band (otherE a) (nm 127)), ifLinear "lean_array_is_marked_linear" a r, cs "lean_free_object" [a], .ret r]
  | .excl => some <| fnO env .excl sinl .obj [(.obj, "a")]
      [.when (cl "LEAN_LIKELY" [isEx a]) (.ret a), .decl .uint "f" (.bin .band (otherE a) (nm 127)),
       .assign "a" (cl "lean_copy_expand_array_nonlinear" [a, vr "false"]), opEq .bor (otherE a) (vr "f"), .ret a]
  | .cp => some <| fnO env .cp sta .obj [(.obj, "a"), (.size, "n"), (.size, "nc")]
      ([.when (cl "LEAN_UNLIKELY" [cl "lean_array_is_marked_linear" [a]])
          (.block ([.assign "a" exA, .decl .size "s" aSize] ++ trimTail nV ++
            [.ret (.cond (.bin .gt (vr "nc") cap) (cl (S .grow) [a, vr "nc"]) a)])),
        .decl .obj "r" (cl "lean_alloc_array" [nV, vr "nc"]), .set (otherE r) (otherE a)] ++
       copyWords (some k) a (cl "lean_array_cptr" [r]) nV ++ [decS a, .ret r])
  | .aop .size false => some <| fnO env (.aop .size false) sinl .obj [(bo, "a")] [.ret (bx (count env.place a))]
  | .aop .usize false => some <| fnO env (.aop .usize false) sinl .size [(bo, "a")] [.ret (count env.place a)]
  | .aop .uget false => some <| fnO env (.aop .uget false) sinl ce [(bo, "a"), (.size, "i")] ([.decl ce "v" (cl (S .ld) [a, i])] ++ incs ++ [.ret (vr "v")])
  | .aop .get false => some <| fnO env (.aop .get false) sinl ce [(bo, "a"), (bo, "i")] [.ret (cl (S (.aop .uget false)) [a, unb i])]
  | .aop .get! false => some <| fnO env (.aop .get! false) sinl ce [(ce, "v"), (bo, "a"), (bo, "i")]
      ([.when (.not (.paren (oob i))) (.ret (cl (S (.aop .uget false)) [a, unb i])), cs "lean_array_get_panic" [bx (nm 0)]] ++ incs ++ [.ret (vr "v")])
  | .aop .ugetBor false => some <| fnO env (.aop .ugetBor false) sinl ce [(bo, "a"), (.size, "i")] [.ret (cl (S .ld) [a, i])]
  | .aop .getBor false => some <| fnO env (.aop .getBor false) sinl ce [(bo, "a"), (bo, "i")] [.ret (cl (S .ld) [a, unb i])]
  | .aop .getBor! false => some <| fnO env (.aop .getBor! false) sinl ce [(ce, "v"), (bo, "a"), (bo, "i")]
      [.when (.not (.paren (oob i))) (.ret (cl (S .ld) [a, unb i])), cs "lean_array_get_panic" [bx (nm 0)], .ret (vr "v")]
  | .aop .uset true => some <| fnO env (.aop .uset true) sinl .obj vPs [hs (S .st) ([a, i, vr "v"] ++ mA), .ret a]
  | .aop .set true => some <| fnO env (.aop .set true) sinl .obj vP [.ret (cl uset_u ([a, unb i, vr "v"] ++ mA))]
  | .aop .set! true => some <| fnO env (.aop .set! true) sinl .obj vP [panicR, .ret (cl uset_u ([a, unb i, vr "v"] ++ mA))]
  | .aop .uset false => some <| fnO env (.aop .uset false) sinl .obj vPs [.ret (cl uset_u ([exA, i, vr "v"] ++ mA))]
  | .aop .set false => some <| fnO env (.aop .set false) sinl .obj vP [.ret (cl uset_u ([exA, unb i, vr "v"] ++ mA))]
  | .aop .set! false => some <| fnO env (.aop .set! false) sinl .obj vP [panicR, .ret (cl uset_u ([exA, unb i, vr "v"] ++ mA))]
  | .aop .push u => some <| fnO env (.aop .push u) sinl .obj [(.obj, "a"), (ce, "v")]
      [.decl .size "s" aSize,
       reserve u cap (.bin .gt (.bin .add s K) cap) (.cond (.bin .lt s (nm (4 * k))) (nm (8 * k)) (.tbin .mul (nm 2) s)) cp,
       hs (S .init) [a, .bin .div s K, vr "v"], setM (.bin .add s K), .ret a]
  | .aop .pop u => some <| fnO env (.aop .pop u) sinl .obj [(.obj, "a")]
      ([.decl .size "s" aSize, .when (.bin .eq s (nm 0)) (.ret a)] ++ truncate u (.bin .sub s K))
  | .aop .extract false => some (extractWords env (some k))
  | .aop .shrink false => some <| fnO env (.aop .shrink false) sinl .obj [(.obj, "a"), (bo, "k")]
      ([.decl .size "s" aSize, .when (oob (vr "k")) (.ret a),
        .decl .size "n" (.tbin .mul K (unb (vr "k")))] ++ truncate false nV)
  | .uswap true =>
    let p := vr "p"
    let q := vr "q"
    let pairTy := C.Ty.named "hpl_w2"
    let pairAt (row : C.Expr) (i : Nat) :=
      C.Expr.deref (.cast (.ptr pairTy) (.paren (.bin .add row (nm i))))
    let swap (ty : C.Ty) (leftSlot rightSlot : C.Expr) : C.Stmt :=
      .block [.decl ty "left" leftSlot, .decl ty "right" rightSlot,
        .set leftSlot (vr "right"), .set rightSlot (vr "left")]
    let pairs := (List.range (k / 2)).map fun i =>
      swap pairTy (pairAt p (2 * i)) (pairAt q (2 * i))
    let tail := if k % 2 == 0 then [] else
      let i := nm (k - 1)
      [swap .obj (.index p i) (.index q i)]
    some <| fnO env (.uswap true) sinl .obj [(.obj, "a"), (.size, "x"), (.size, "y")]
      ([.decl (.ptr .obj) "p" (wE a (vr "x")), .decl (.ptr .obj) "q" (wE a (vr "y"))] ++ pairs ++ tail ++ [.ret a])
  | .aop .swap true => some <| fnO env (.aop .swap true) sinl .obj [(.obj, "a"), (bo, "i"), (bo, "j")] [.ret (cl (S (.uswap true)) [a, unb i, unb j])]
  | .uswap false => some <| fnO env (.uswap false) sinl .obj [(.obj, "a"), (.size, "x"), (.size, "y")] [.ret (cl (S (.uswap true)) [exA, vr "x", vr "y"])]
  | .aop .swap false => some <| fnO env (.aop .swap false) sinl .obj [(.obj, "a"), (bo, "i"), (bo, "j")] [.ret (cl (S (.aop .swap true)) [exA, i, j])]
  | .aop .swapIfInBounds true => some <| fnO env (.aop .swapIfInBounds true) sinl .obj [(.obj, "a"), (bo, "i"), (bo, "j")] [.when (lors (oobL i ++ oobL j)) (.ret a), .ret (cl (S (.aop .swap true)) [a, i, j])]
  | .aop .swapIfInBounds false => some <| fnO env (.aop .swapIfInBounds false) sinl .obj [(.obj, "a"), (bo, "i"), (bo, "j")] [.when (lors (oobL i ++ oobL j)) (.ret a), .ret (cl (S (.aop .swap true)) [exA, i, j])]
  | .aop .replicate false => some <| fnO env (.aop .replicate false) sinl .obj [(bo, "c"), (ce, "v")]
      ([big (vr "c"), .decl .size "n" (unb (vr "c")),
        .when (.bin .eq nV (nm 0)) (.block (decs ++ [.decl .obj "z" (cl "lean_alloc_array" [nm 0, nm 0]), .set (otherE (vr "z")) full, .ret (vr "z")])),
        .decl .obj "a" (cl "lean_alloc_array" [.tbin .mul K nV, .tbin .mul K nV]), .set (otherE a) full] ++
       ps.map (fun p => .call none (.fx .incN) [p, .bin .sub nV (nm 1)]) ++
       [forUp "k" .size nV (hs (S .init) [a, vr "k", vr "v"]), .ret a])
  | .aop .mkEmpty false => some <| fnO env (.aop .mkEmpty false) sinl .obj [(bo, "c")]
      [big (vr "c"), .decl .obj "a" (cl "lean_alloc_array" [nm 0, .tbin .mul K (unb (vr "c"))]), .set (otherE a) full, .ret a]
  | .aop .reverse false => some <| fnO env (.aop .reverse false) sinl .obj [(.obj, "a")]
      [.decl .size "n" (count env.place a), .when (.bin .lt nV (nm 2)) (.ret a), .assign "a" exA, .decl .size "y" (.bin .sub nV (nm 1)),
        .forLoop [.decl .size "x" (nm 0)] (.bin .lt (vr "x") (vr "y")) [.assign "x" (.bin .add (vr "x") (nm 1)), .assign "y" (.bin .sub (vr "y") (nm 1))]
          (hs (S (.uswap true)) [a, vr "x", vr "y"]),
       .ret a]
  | .aop .append u =>
    let need := C.Expr.bin .add s m
    some <| fnO env (.aop .append u) sinl .obj [(.obj, "a"), (bo, "b")]
      ([.decl .size "s" aSize, .decl .size "m" (pcall .arraySize [vr "b"]), .when (.bin .eq m (nm 0)) (.ret a),
        reserve u cap (.bin .gt need cap) (appendCapacity need s) cp,
        opEq .band (otherE a) (.bin .bor (otherE (vr "b")) (nm 128))] ++
       copyWords (some k) (vr "b") (.bin .add (cl "lean_array_cptr" [a]) s) m ++ [setM need, .ret a])
  | _ => none

private def ptrRow (env : Env) (op : Op) : Option C.Top :=
  let e := env.e
  let a := vr "a"
  let i := vr "i"
  let j := vr "j"
  let v := vr "v"
  let c := vr "c"
  let r := vr "r"
  let unchecked (suffix : String) := cl (Rt.uncheckedName ("lean_array_" ++ suffix))
  let one (op : Op) (ret : C.Ty) (ps : List (C.Ty × String)) (body : C.Expr) : Option C.Top := some (fnO env op sinl ret ps [.ret body])
  match op with
  | .aop .extract false => some (extractWords env none)
  | .aop .size false => one (.aop .size false) .obj [(bo, "a")] (cl "hpl_array_get_size" [a])
  | .aop .usize false => one (.aop .usize false) .size [(bo, "a")] (count env.place a)
  | .aop .get! false =>
    let pu := Conv.slotted .unbox .copy e r
    some <| fnO env (.aop .get! false) sinl .obj [(bo, "def"), (bo, "a"), (bo, "i")]
      ([.when (.bin .land (isSc i) (.bin .lt (unb i) (count env.place a))) (.ret (cl "lean_array_uget" [a, unb i])),
        incS (vr "def"), .decl .obj "r" (cl "lean_array_get_panic" [vr "def"])] ++ pu.1 ++ [.decl .obj "v" pu.2, decS r, .ret v])
  | .aop .get false => one (.aop .get false) .obj [(bo, "a"), (bo, "i")] (cl "lean_array_fget" [a, i])
  | .aop .uget false => one (.aop .uget false) .obj [(bo, "a"), (.size, "i")] (cl "lean_array_uget" [a, i])
  | .aop .ugetBor false => one (.aop .ugetBor false) .obj [(bo, "a"), (.size, "i")] (cl "lean_array_get_core" [a, i])
  | .aop .getBor false => one (.aop .getBor false) .obj [(bo, "a"), (bo, "i")] (cl "lean_array_get_core" [a, unb i])
  | .aop .set! false => one (.aop .set! false) .obj [(.obj, "a"), (bo, "i"), (.obj, "v")] (cl "hpl_array_set" [a, i, v])
  | .aop .set false => one (.aop .set false) .obj [(.obj, "a"), (bo, "i"), (.obj, "v")] (cl "hpl_array_fset" [a, i, v])
  | .aop .uset false => one (.aop .uset false) .obj [(.obj, "a"), (.size, "i"), (.obj, "v")] (cl "hpl_array_uset" [a, i, v])
  | .aop .push false => one (.aop .push false) .obj [(.obj, "a"), (.obj, "v")] (cl "lean_array_push" [a, v])
  | .aop .pop false => one (.aop .pop false) .obj [(.obj, "a")] (cl "hpl_array_pop" [a])
  | .aop .swap false => one (.aop .swap false) .obj [(.obj, "a"), (bo, "i"), (bo, "j")] (cl "hpl_array_fswap" [a, i, j])
  | .aop .swapIfInBounds false => one (.aop .swapIfInBounds false) .obj [(.obj, "a"), (bo, "i"), (bo, "j")] (cl "hpl_array_swap" [a, i, j])
  | .aop .set! true => one (.aop .set! true) .obj [(.obj, "a"), (bo, "i"), (.obj, "v")] (unchecked "set" [a, i, v])
  | .aop .set true => one (.aop .set true) .obj [(.obj, "a"), (bo, "i"), (.obj, "v")] (unchecked "fset" [a, i, v])
  | .aop .uset true => one (.aop .uset true) .obj [(.obj, "a"), (.size, "i"), (.obj, "v")] (unchecked "uset" [a, i, v])
  | .aop .push true => one (.aop .push true) .obj [(.obj, "a"), (.obj, "v")] (unchecked "push" [a, v])
  | .aop .pop true => one (.aop .pop true) .obj [(.obj, "a")] (unchecked "pop" [a])
  | .aop .swap true => one (.aop .swap true) .obj [(.obj, "a"), (bo, "i"), (bo, "j")] (unchecked "fswap" [a, i, j])
  | .aop .swapIfInBounds true => one (.aop .swapIfInBounds true) .obj [(.obj, "a"), (bo, "i"), (bo, "j")] (unchecked "swap" [a, i, j])
  | .aop .replicate false => some <| fnO env (.aop .replicate false) sinl .obj [(bo, "c"), (.obj, "v")] [incS c, .ret (cl "lean_mk_array" [c, v])]
  | .aop .mkEmpty false => one (.aop .mkEmpty false) .obj [(bo, "c")] (cl "lean_mk_empty_array_with_capacity" [c])
  | _ => none

private def fixedRow (env : Env) (k : Nat) (op : Op) : Option C.Top :=
  let e := env.e
  let S := env.sym
  let nT : C.Ty := .named (tyName env.t)
  let ce := cTyC e
  let K := nm k
  let a := vr "a"
  let i := vr "i"
  let j := vr "j"
  let v := vr "v"
  let ix := unb i
  let ae (x i : C.Expr) : C.Expr := .index (.member x "e") i
  match op with
  | .getOob =>
    let px := Conv.slotted .box .copy e (vr "def")
    let pu := Conv.slotted .unbox .copy e (vr "r")
    some <| fnO env .getOob { scope := .static, attrs := [.noinline, .cold] } ce [(ce, "def")]
      (px.1 ++ [.decl .obj "r" (cl "lean_array_get_panic" [px.2])] ++ pu.1 ++ [.decl ce "v" pu.2, decS (vr "r"), .ret v])
  | .aop .get! false => some <| fnO env (.aop .get! false) sinl ce [(ce, "def"), (nT, "a"), (bo, "i")] [
      .when (cl "LEAN_LIKELY" [.bin .land (isSc i) (.bin .lt ix K)]) (.ret (ae a ix)), .ret (cl (S .getOob) [vr "def"])]
  | .aop .get false => some <| fnO env (.aop .get false) sinl ce [(nT, "a"), (bo, "i")] [.ret (ae a ix)]
  | .aop .uget false => some <| fnO env (.aop .uget false) sinl ce [(nT, "a"), (.size, "i")] [.ret (ae a i)]
  | .aop .getBor! false => some <| fnO env (.aop .getBor! false) sinl ce [(ce, "def"), (nT, "a"), (bo, "i")] [.ret (cl (S (.aop .get! false)) [vr "def", a, i])]
  | .aop .getBor false => some <| fnO env (.aop .getBor false) sinl ce [(nT, "a"), (bo, "i")] [.ret (ae a ix)]
  | .aop .ugetBor false => some <| fnO env (.aop .ugetBor false) sinl ce [(nT, "a"), (.size, "i")] [.ret (ae a i)]
  | .aop .set false => some <| fnO env (.aop .set false) sinl nT [(nT, "a"), (bo, "i"), (ce, "v")] [.set (ae a ix) v, .ret a]
  | .aop .uset false => some <| fnO env (.aop .uset false) sinl nT [(nT, "a"), (.size, "i"), (ce, "v")] [.set (ae a i) v, .ret a]
  | .aop .set! false => some <| fnO env (.aop .set! false) sinl nT [(nT, "a"), (bo, "i"), (ce, "v")] [
      .when (cl "LEAN_UNLIKELY" [.bin .lor (.not (isSc i)) (.bin .ge ix K)]) (.block [decS (cl "lean_array_set_panic" [bx (nm 0), bx (nm 0)]), .ret a]),
      .set (ae a ix) v, .ret a]
  | .aop .swap false => some <| fnO env (.aop .swap false) sinl nT [(nT, "a"), (bo, "i"), (bo, "j")] [
      .decl ce "t" (ae a ix), .set (ae a ix) (ae a (unb j)), .set (ae a (unb j)) (vr "t"), .ret a]
  | .aop .swapIfInBounds false => some <| fnO env (.aop .swapIfInBounds false) sinl nT [(nT, "a"), (bo, "i"), (bo, "j")] [
      .when (.bin .lor (.bin .lor (.bin .lor (.not (isSc i)) (.not (isSc j))) (.bin .ge ix K)) (.bin .ge (unb j) K)) (.ret a),
      .ret (cl (S (.aop .swap false)) [a, i, j])]
  | _ => none

private def sarrOrder : List Op :=
  [.box, .unbox, .boxm, .unboxm, .excl, .aop .size false, .aop .usize false, .oobD, .getOob, .aop .get! false, .getBangP, .aop .get false, .aop .uget false,
   .aop .set! false, .aop .set false, .aop .uset false, .aop .push false, .aop .pop false, .aop .swap false, .aop .swapIfInBounds false,
   .aop .set true, .aop .uset true, .aop .set! true, .aop .swap true, .uswap true, .uswap false, .aop .swapIfInBounds true, .aop .push true, .aop .pop true, .aop .append true,
   .aop .replicate false, .aop .mkEmpty false, .aop .shrink false, .aop .extract false, .aop .reverse false, .aop .append false]

def order : Ty.ArrPlace → List Op
  | .contig => .wr :: .cp :: sarrOrder
  | .planar => [.rd, .wr, .cp, .ensure] ++ sarrOrder
  | .strided _ =>
    [.ld, .init, .st, .grow, .box, .unbox, .boxm, .unboxm, .excl, .cp, .aop .size false, .aop .usize false,
     .aop .uget false, .aop .get false, .aop .get! false, .aop .ugetBor false, .aop .getBor false, .aop .getBor! false,
     .aop .uset true, .aop .set true, .aop .set! true, .aop .uset false, .aop .set false, .aop .set! false,
     .aop .push true, .aop .push false, .aop .pop true, .aop .pop false, .aop .shrink false,
     .uswap true, .aop .swap true, .uswap false, .aop .swap false, .aop .swapIfInBounds true, .aop .swapIfInBounds false,
     .aop .replicate false, .aop .mkEmpty false, .aop .extract false, .aop .reverse false, .aop .append true, .aop .append false]
  | .ptr =>
    [.box, .unbox, .boxm, .unboxm, .aop .size false, .aop .usize false, .aop .get! false, .aop .get false, .aop .uget false, .aop .ugetBor false, .aop .getBor false,
     .aop .set! false, .aop .set false, .aop .uset false, .aop .push false, .aop .pop false, .aop .swap false, .aop .swapIfInBounds false,
     .aop .set! true, .aop .set true, .aop .uset true, .aop .push true, .aop .pop true, .aop .swap true, .aop .swapIfInBounds true,
     .aop .replicate false, .aop .mkEmpty false, .aop .extract false]
  | .fixed _ =>
    [.box, .unbox, .boxm, .unboxm, .getOob, .aop .get! false, .aop .get false, .aop .uget false, .aop .getBor! false, .aop .getBor false, .aop .ugetBor false,
     .aop .set false, .aop .uset false, .aop .set! false, .aop .swap false, .aop .swapIfInBounds false]

def row (env : Env) : Op → Option C.Top :=
  match env.place with
  | .contig | .planar => sarrRow env
  | .strided k => stridedRow env k
  | .ptr => ptrRow env
  | .fixed k => fixedRow env k

def Env.has (env : Env) (o : Op) : Bool := (order env.place).contains o && (row env o).isSome

def ensureSym (lay : Gear.Layout.Data) (t? : Option Ty) : String :=
  match t?.bind (Env.of? lay) with
  | some env => if env.has .ensure then env.sym .ensure else "hpl_ensure_exclusive"
  | none => "hpl_ensure_exclusive"

def head (env : Env) : List C.Top :=
  let e := env.e
  match env.place with
  | .contig => [.comment s!"Array ({e.show}), contiguous"]
  | .planar => [.comment s!"Array ({e.show}), planar: one plane per field, plane k at capacity * offset_k: {", ".intercalate ((Soa.planes env.wordBytes e).map fun (p, lt, _, off) => s!"{p.drop 1}:{cTy lt}@{off}")}"]
  | .strided k => [.comment s!"Array ({e.show}), strided: {k} words per element"]
  | .ptr => [.comment s!"Array ({e.show}), a pointer array of hpl's layout"]
  | .fixed k =>
    let n := tyName env.t
    let ce := cTyC e
    [.comment s!"{env.t.show}, by value",
     .typedef (.uni [.agg ((List.range k).map fun _ => ce) ((List.range k).map (s!"f{·}")), .arrN ce k] ["", "e"]) n,
     .item (.staticAssert (.bin .eq (.sizeof n) (.bin .mul (nm k) (.sizeof ce.spell))) s!"hpl: {env.t.show}: the members of a by-value array are contiguous")]

def defs (env : Env) (conv : Op → Option C.Top := fun _ => none) : List C.Top :=
  head env ++ (order env.place).filterMap (fun o => (conv o).orElse fun _ => row env o)

def emit (env : Env) (o : Op) (args : List C.Expr) : Except String C.Rhs :=
  match env.place, o with
  | .strided _, .aop (.small m) false => .ok (.pure (.paren (.bin .eq (.paren (.bin .band (pcall .ptrOther args) (decE m))) (decE m))))
  | _, _ =>
    if env.has o then .ok (crhs (env.sym o) args)
    else .error s!"leaner: internal: no array operation {o.suffix} for the placement {reprStr env.place} of {env.t.show}"

end ArrOp

end Hpl.EmitC
