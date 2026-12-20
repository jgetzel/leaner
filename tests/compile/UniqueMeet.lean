-- decls: uIncL pIncL uIncTr pIncTr uMirTr pMirTr uIncMx pIncMx pIncMy pIncRo uIncRo uBumpPs pBumpQ pBumpP uPushA pPushA Tr.left Tr.right Mx.slot0 Mx.slot1 My.slot0 My.slot1 Ro.kids s3230g0 s3230g1 s3230f0 s3230f1 s3230f2 s3230f3 s3231f0 s3231f1 s3231f2 s3231f3 s3232g0 s3232g1 s3232f0 s3232f1 s3232f2 s3232f3 s3233g0 s3233g1 s3233f0 s3233f1 s3233f2 s3234g0 s3234f0 s3234f1
import Leaner.Annot
import Leaner.Annot.Expect
@[extern "hpl_live_blocks"] opaque liveBlocks : IO Nat
set_option linter.unusedVariables false
inductive Tr where
  | lf
  | nd (l : Tr) (v : UInt64) (r : Tr)
  deriving Inhabited
inductive Mx where
  | e
  | a (x : UInt64) (t : Mx)
  | b (t : Mx) (y : UInt64)
  | c (t : Mx) (u : Mx)
  deriving Inhabited
inductive My where
  | e
  | c (t : My) (u : My)
  | d (s : String) (t : My)
  deriving Inhabited
inductive Ro where
  | lv (v : UInt64)
  | br (cs : List Ro) (w : UInt64)
  deriving Inhabited
structure P where
  xs : Array UInt64
  n : Nat
  deriving Inhabited
structure Q where
  ps : Array P
  tag : String
  l : List UInt64
  deriving Inhabited
def Tr.mk : Nat → UInt64 → Tr
  | 0, _ => .lf
  | d + 1, v => .nd (Tr.mk d (2 * v)) v (Tr.mk d (2 * v + 1))
def Tr.sh : Tr → String
  | .lf => "."
  | .nd l v r => s!"({l.sh} {v} {r.sh})"
def Tr.left : Tr → Tr
  | .nd l _ _ => l
  | .lf => .lf
def Tr.right : Tr → Tr
  | .nd _ _ r => r
  | .lf => .lf
def Mx.mk : Nat → UInt64 → Mx
  | 0, _ => .e
  | n + 1, v => match v % 3 with
    | 0 => .a v (Mx.mk n (v + 1))
    | 1 => .b (Mx.mk n (v + 2)) v
    | _ => .c (Mx.mk n (v + 1)) (Mx.mk (n / 2) (v + 5))
def My.mk : Nat → UInt64 → My
  | 0, _ => .e
  | n + 1, v => if v % 2 == 0 then .c (My.mk n (v + 1)) (My.mk (n / 2) (v + 3)) else .d s!"s{v}" (My.mk n (v + 3))
def My.sh : My → String
  | .e => "e"
  | .c t u => s!"c({t.sh},{u.sh})"
  | .d s t => s!"d{s}({t.sh})"
def My.slot0 : My → My
  | .c t _ => t
  | _ => .e
def My.slot1 : My → My
  | .c _ t => t
  | .d _ t => t
  | _ => .e
def Mx.sh : Mx → String
  | .e => "e"
  | .a x t => s!"a{x}({t.sh})"
  | .b t y => s!"b({t.sh}){y}"
  | .c t u => s!"c({t.sh},{u.sh})"
def Mx.slot0 : Mx → Mx
  | .a _ t => t
  | .b t _ => t
  | .c t _ => t
  | _ => .e
def Mx.slot1 : Mx → Mx
  | .c _ t => t
  | _ => .e
partial def Ro.sh : Ro → String
  | .lv v => toString v
  | .br cs w => s!"[{" ".intercalate (cs.map Ro.sh)}|{w}]"
def Ro.shs (rs : List Ro) : String := " ".intercalate (rs.map Ro.sh)
def Ro.kids : Ro → List Ro
  | .br cs _ => cs
  | .lv _ => []
def Ro.mk : Nat → UInt64 → Ro
  | 0, v => .lv v
  | d + 1, v => .br ((List.range (1 + v.toNat % 3)).map fun i => Ro.mk d (v + i.toUInt64)) v
def P.sh (p : P) : String := s!"P{p.xs}/{p.n}"
def Q.sh (q : Q) : String := s!"Q{q.ps.toList.map P.sh}/{q.tag}/{q.l}"
def mkL (n : Nat) (s : UInt64) : List UInt64 := (List.range n).map fun i => i.toUInt64 * 3 + s
def mkP (n : Nat) (s : UInt64) : P := { xs := ((List.range n).map (·.toUInt64 + s)).toArray, n := n }
def mkQ (n : Nat) (s : UInt64) : Q :=
  { ps := ((List.range n).map (fun i => mkP (i % 3 + 1) (s + i.toUInt64))).toArray, tag := s!"t{s}", l := mkL (n % 4) s }
@[noinline] def uIncL (l : unique (List UInt64)) (k : UInt64) : unique (List UInt64) :=
  match l with
  | [] => []
  | x :: xs => (x + k) :: uIncL xs k
@[noinline] def pIncL (l : List UInt64) (k : UInt64) : List UInt64 :=
  match l with
  | [] => []
  | x :: xs => (x + k) :: pIncL xs k
@[noinline] def uIncTr (t : unique Tr) (k : UInt64) : unique Tr :=
  match t with
  | .lf => .lf
  | .nd l v r => .nd (uIncTr l k) (v + k) (uIncTr r k)
@[noinline] def pIncTr (t : Tr) (k : UInt64) : Tr :=
  match t with
  | .lf => .lf
  | .nd l v r => .nd (pIncTr l k) (v + k) (pIncTr r k)
@[noinline] def uMirTr (t : unique Tr) : unique Tr :=
  match t with
  | .lf => .lf
  | .nd l v r => .nd (uMirTr r) v (uMirTr l)
@[noinline] def pMirTr (t : Tr) : Tr :=
  match t with
  | .lf => .lf
  | .nd l v r => .nd (pMirTr r) v (pMirTr l)
@[noinline] def uIncMx (m : unique Mx) (k : UInt64) : unique Mx :=
  match m with
  | .e => .e
  | .a x t => .a (x + k) (uIncMx t k)
  | .b t y => .b (uIncMx t k) (y + k)
  | .c t u => .c (uIncMx t k) (uIncMx u k)
@[noinline] def pIncMx (m : Mx) (k : UInt64) : Mx :=
  match m with
  | .e => .e
  | .a x t => .a (x + k) (pIncMx t k)
  | .b t y => .b (pIncMx t k) (y + k)
  | .c t u => .c (pIncMx t k) (pIncMx u k)
@[noinline] def pIncMy (m : My) (k : UInt64) : My :=
  match m with
  | .e => .e
  | .c t u => .c (pIncMy t k) (pIncMy u k)
  | .d s t => .d (s.push 'k') (pIncMy t k)
@[noinline] partial def pIncRo (r : Ro) (k : UInt64) : Ro :=
  match r with
  | .lv v => .lv (v + k)
  | .br cs w => .br (cs.map (pIncRo · k)) (w + k)
@[noinline] def uIncRo (r : unique Ro) (k : UInt64) : unique Ro :=
  match r with
  | .lv v => .lv (v + k)
  | .br cs w => .br (cs.map (pIncRo · k)) (w + k)
@[noinline] def uBumpPs (ps : unique (Array P)) (k : UInt64) : unique (Array P) :=
  ps.modify 0 (fun p => { p with xs := p.xs.push k })
@[noinline] def pBumpQ (q : Q) (k : UInt64) : Q :=
  { q with ps := q.ps.modify 0 (fun p => { p with xs := p.xs.push k }) }
@[noinline] def pBumpP (p : P) (k : UInt64) : P := { p with xs := p.xs.push k, n := p.n + 1 }
@[noinline] def uPushA (a : unique (Array UInt64)) (k : UInt64) : unique (Array UInt64) := a.push k
@[noinline] def pPushA (a : Array UInt64) (k : UInt64) : Array UInt64 := a.push k
@[noinline] def s3230g0 (x :  (Tr)) (k : UInt64) :  (Tr) :=
  let a : Tr := (x).right
  let y : Tr := pIncTr x k
  (Tr.nd a 0 y)

@[noinline] def s3230g1 (x :  (Tr)) (k : UInt64) :  (Tr) :=
  let a : Tr := (match x with | .nd _ _ r => r | .lf => .lf)
  let y : Tr := pIncTr x k
  (Tr.nd a 0 y)

@[noinline] def s3230f0 (x : (P)) (k : UInt64) : String :=
  let v1 : Array UInt64 := (x).xs
  let v4 : Array UInt64 := (x).xs
  let v4b : Array UInt64 := (x).xs
  let v5 := fun (_ : Unit) => (toString v1)
  let v6 : Array UInt64 := (x).xs
  let v7 := fun (_ : Unit) => (toString v4)
  " ".intercalate [(v5 ()), (toString v6), (x).sh, (toString v4b), (v7 ())]

@[noinline] def s3230f1 (x :  (List Tr)) (k : UInt64) : String :=
  let v1 : Tr := (match x with | .nd l _ _ :: _ => l | _ => .lf)
  let v2 : List Tr := Id.run do
    let mut acc := x
    for i in [0:(k % 3).toNat + 1] do
      acc := ((acc).modify 1 (pIncTr · (k + i.toUInt64)))
    return acc
  let v3 : Tr := (v1).right
  let v3b : Tr := (v1).right
  let v3u : Tr := pMirTr v1
  let v4 : Tr := (match v2 with | .nd l _ _ :: _ => l | _ => .lf)
  let v5 : Tr := Id.run do
    let mut acc := v4
    for i in [0:(k % 3).toNat + 1] do
      acc := pIncTr acc (k + i.toUInt64)
    return acc
  let v6 : List (Tr) := [v5]
  let v7 : Tr := pMirTr v3
  " ".intercalate [(v7).sh, (toString ((v2).map Tr.sh)), (v3u).sh, (toString (v6.map fun u => (u).sh))]

@[noinline] def s3230f2 (x : (Tr)) (k : UInt64) : String :=
  let v1 : Tr := (x).left
  let v2 : Tr := (x).left.left
  let v2d : Tr := (match v2 with | .nd l _ _ => l | .lf => .lf)
  let v2w : Tr := (x).left.left
  let v2u : Tr := pMirTr x
  let v3 : Tr := (v1).left
  let v3u : Tr := pMirTr v1
  " ".intercalate [(v2).sh, (v2d).sh, (v3u).sh, (v2u).sh, (v3).sh, (v2w).sh]

@[noinline] def s3230f3 (x : (List UInt64)) (k : UInt64) : String :=
  let v1 : String := (toString x)
  let v2 : List (List UInt64) := [x]
  " ".intercalate [(toString (v2.map fun u => (toString u))), v1, (toString x)]

@[noinline] def s3231f0 (x : (Q)) (k : UInt64) : String :=
  let v1 : Q := pBumpQ x k
  let v2 : Q := { x with ps := (x).ps.map fun p => { p with n := p.n + 1 } }
  let v3 : Q := { x with ps := uBumpPs (copy x.ps) k }
  " ".intercalate [(v1).sh, (v2).sh, (v3).sh, (x).sh]

@[noinline] def s3231f1 (x : (Q)) (k : UInt64) : String :=
  let v1 : Array UInt64 := ((x).ps.getD 0 default).xs
  let v2 : P := ((x).ps.getD 0 default)
  " ".intercalate [(v2).sh, (x).sh, (toString v1)]

@[noinline] def s3231f2 (x : (My)) (k : UInt64) : String :=
  let v1 := fun (_ : Unit) => (x).sh
  let v2 : String := (x).sh
  let v3 := fun (_ : Unit) => (x).sh
  let v4 : My := pIncMy x k
  let v5 : My := (My.c v4 v4)
  " ".intercalate [(v3 ()), (v1 ()), v2, (v5).sh]

@[noinline] def s3231f3 (x :  (Mx)) (k : UInt64) : String :=
  let v1 : Mx := Id.run do
    let mut acc := x
    for i in [0:(k % 3).toNat + 1] do
      acc := pIncMx acc (k + i.toUInt64)
    return acc
  let v2 : Mx := (Mx.c v1 x)
  " ".intercalate [(v2).sh]

@[noinline] def s3232g0 (x : (Tr)) (k : UInt64) : (Tr) :=
  let a : Tr := (x).left
  let y : Tr := pMirTr x
  (Tr.nd a 0 y)

@[noinline] def s3232g1 (x :  (Mx)) (k : UInt64) :  (Mx) :=
  let a : Mx := (match x with | .a _ t | .b t _ => t | _ => .e)
  let y : Mx := pIncMx x k
  (Mx.c a y)

@[noinline] def s3232f0 (x : unique (List UInt64)) (k : UInt64) : String :=
  let v1 : List UInt64 := Id.run do
    let mut acc := x
    for i in [0:(k % 3).toNat + 1] do
      acc := ((acc).map (· + (k + i.toUInt64)))
    return acc
  let v2 : List UInt64 := (v1 ++ v1)
  " ".intercalate [(toString v2), (toString v1)]

@[noinline] def s3232f1 (x : (Tr)) (k : UInt64) : String :=
  let v1 : Tr := Id.run do
    let mut acc := x
    for i in [0:(k % 3).toNat + 1] do
      acc := pIncTr acc (k + i.toUInt64)
    return acc
  let v2 : Tr := Id.run do
    let mut acc := v1
    for i in [0:(k % 3).toNat + 1] do
      acc := pIncTr acc (k + i.toUInt64)
    return acc
  let v3 : Tr := (match v2 with | .nd l _ _ => l | .lf => .lf)
  let v4 := fun (_ : Unit) => (x).sh
  " ".intercalate [(x).sh, (v2).sh, (v4 ()), (v3).sh]

@[noinline] def s3232f2 (x : unique (List Tr)) (k : UInt64) : String :=
  let v1 : List Tr := ((x).map (pIncTr · k))
  let v2 : List Tr × UInt64 := (v1, k)
  let v3 : Tr := (match v1 with | .nd l _ _ :: _ => l | _ => .lf)
  let v4 : List Tr := ((v1).set 0 .lf)
  let v5 : Array (List Tr) := #[v4, v4]
  let v6 : String := (v3).sh
  let v7 : Tr := (match v4 with | t :: _ => t | [] => .lf)
  " ".intercalate [v6, (toString ((v2.1).map Tr.sh)), (toString (v5.toList.map fun u => (toString ((u).map Tr.sh)))), (v7).sh]

@[noinline] def s3232f3 (x : (Tr)) (k : UInt64) : String :=
  let v1 : Tr := s3232g0 x k
  let v2 : Tr := Id.run do
    let mut acc := v1
    for i in [0:(k % 3).toNat + 1] do
      acc := uMirTr acc
    return acc
  let v3 : Tr := (x).left.left
  let v4 : Tr := (match v1 with | .nd (.nd l _ _) _ _ => l | _ => .lf)
  let v5 : Tr := (match x with | .nd _ _ r => r | .lf => .lf)
  let v5b : Tr := (match x with | .nd _ _ r => r | .lf => .lf)
  let v6 : Tr := (match x with | .nd _ _ (.nd l _ _) => l | _ => .lf)
  let v6d : Tr := (match v6 with | .nd l _ _ => l | .lf => .lf)
  let v6w : Tr := (match x with | .nd _ _ (.nd l _ _) => l | _ => .lf)
  let v6u : Tr := uIncTr x k
  let v7 : Tr := (match v5b with | .nd _ _ (.nd l _ _) => l | _ => .lf)
  " ".intercalate [(v3).sh, (v4).sh, (v6).sh, (v6d).sh, (v7).sh, (v5).sh]

@[noinline] def s3233g0 (x : (Tr)) (k : UInt64) : (Tr) :=
  let a : Tr := (match x with | .nd (.nd l _ _) _ _ => l | _ => .lf)
  let y : Tr := pIncTr x k
  (Tr.nd a 0 y)

@[noinline] def s3233g1 (x : (Tr)) (k : UInt64) : (Tr) :=
  let a : Tr := (match x with | .nd l _ _ => l | .lf => .lf)
  let y : Tr := pIncTr x k
  (Tr.nd a 0 y)

@[noinline] def s3233f0 (x :  (P)) (k : UInt64) : String :=
  let v1 : Array UInt64 := (x).xs
  let v2 : Array UInt64 := Id.run do
    let mut acc := v1
    for i in [0:(k % 3).toNat + 1] do
      acc := pPushA acc (k + i.toUInt64)
    return acc
  " ".intercalate [(toString v1), (toString v2)]

@[noinline] def s3233f1 (x : (My)) (k : UInt64) : String :=
  let v1 : My := (x).slot0
  let v2 : My := (x).slot1
  let v4 : My := Id.run do
    let mut acc := v2
    for i in [0:(k % 3).toNat + 1] do
      acc := pIncMy acc (k + i.toUInt64)
    return acc
  let v5 : My := (match v4 with | .c _ t | .d _ t => t | _ => .e)
  let v6 : My := (match v2 with | .c _ t | .d _ t => t | _ => .e)
  let v6b : My := (match v2 with | .c _ t | .d _ t => t | _ => .e)
  " ".intercalate [(v4).sh, (v6b).sh, (v5).sh, (v6).sh, (v2).sh]

@[noinline] def s3233f2 (x : (List UInt64)) (k : UInt64) : String :=
  let v1 : List (List UInt64) := [x]
  let v2 : List UInt64 := ((x).drop 2)
  let v3 : List UInt64 := (match x with | _ :: t => t | [] => [])
  let v3b : List UInt64 := (x).tail
  let v4 := fun (_ : Unit) => (toString v2)
  let v5 : Array (List UInt64) := #[v3b, v3b]
  " ".intercalate [(toString (v1.map fun u => (toString u))), (toString (v5.toList.map fun u => (toString u))), (toString v2), (v4 ()), (toString v3b), (toString v3), (toString x)]

@[noinline] def s3234g0 (x :  (Tr)) (k : UInt64) :  (Tr) :=
  let a : Tr := (match x with | .nd (.nd l _ _) _ _ => l | _ => .lf)
  let y : Tr := pMirTr x
  (Tr.nd a 0 y)

@[noinline] def s3234f0 (x : (List UInt64)) (k : UInt64) : String :=
  let v1 : List UInt64 := (x).tail
  let v2 : List UInt64 := ((x).set 0 k)
  let v3 : List UInt64 := ((x).drop 2)
  " ".intercalate [(toString x), (toString v3), (toString v2)]

@[noinline] def s3234f1 (x :  (List UInt64)) (k : UInt64) : String :=
  let v1 : List UInt64 := Id.run do
    let mut acc := x
    for i in [0:(k % 3).toNat + 1] do
      acc := pIncL acc (k + i.toUInt64)
    return acc
  let v2 : List UInt64 := ((v1).map (· + k))
  let v3 : List UInt64 := ((v2).drop 1)
  let v3d : List UInt64 := (v3).tail
  let v3w : List UInt64 := (v2).tail
  let v3u : List UInt64 := pIncL v2 k
  let v4 : List UInt64 := (v3).tail.tail
  let v5 : List UInt64 := Id.run do
    let mut acc := v3d
    for i in [0:(k % 3).toNat + 1] do
      acc := ((acc).map (· + (k + i.toUInt64)))
    return acc
  " ".intercalate [(toString v4), (toString v3), (toString v5), (toString v3u)]

def run3230 (z : UInt64) : IO Unit := do
  IO.println s!"s3230f0: {s3230f0 (mkP 5 (937 ^^^ z)) (40 ^^^ z)}"
  let w1 : P := (mkP 2 (891 ^^^ z))
  IO.println s!"s3230f0: {s3230f0 w1 (17 ^^^ z)} {(w1).sh}"
  IO.println s!"s3230f0: {s3230f0 (mkP 5 (586 ^^^ z)) (19 ^^^ z)}"
  let w3 : P := (mkP 0 (799 ^^^ z))
  IO.println s!"s3230f0: {s3230f0 w3 (26 ^^^ z)} {(w3).sh}"
  IO.println s!"s3230f1: {s3230f1 (id [Tr.mk 2 (483 ^^^ z), Tr.mk 1 ((483 ^^^ z) + 1), .lf]) (19 ^^^ z)}"
  let w1 : List Tr := [Tr.mk 0 (531 ^^^ z), Tr.mk 0 ((531 ^^^ z) + 1), .lf]
  IO.println s!"s3230f1: {s3230f1 (id w1) (28 ^^^ z)} {(toString ((w1).map Tr.sh))}"
  IO.println s!"s3230f1: {s3230f1 (id [Tr.mk 1 (968 ^^^ z), Tr.mk 0 ((968 ^^^ z) + 1), .lf]) (39 ^^^ z)}"
  let w3 : List Tr := [Tr.mk 0 (716 ^^^ z), Tr.mk 0 ((716 ^^^ z) + 1), .lf]
  IO.println s!"s3230f1: {s3230f1 (id w3) (18 ^^^ z)} {(toString ((w3).map Tr.sh))}"
  IO.println s!"s3230f2: {s3230f2 (Tr.mk 1 (336 ^^^ z)) (20 ^^^ z)}"
  let w1 : Tr := (Tr.mk 1 (787 ^^^ z))
  IO.println s!"s3230f2: {s3230f2 w1 (38 ^^^ z)} {(w1).sh}"
  IO.println s!"s3230f2: {s3230f2 (Tr.mk 2 (843 ^^^ z)) (36 ^^^ z)}"
  let w3 : Tr := (Tr.mk 0 (588 ^^^ z))
  IO.println s!"s3230f2: {s3230f2 w3 (9 ^^^ z)} {(w3).sh}"
  IO.println s!"s3230f3: {s3230f3 (mkL 1 (374 ^^^ z)) (47 ^^^ z)}"
  let w1 : List UInt64 := (mkL 5 (458 ^^^ z))
  IO.println s!"s3230f3: {s3230f3 w1 (3 ^^^ z)} {(toString w1)}"
  IO.println s!"s3230f3: {s3230f3 (mkL 0 (71 ^^^ z)) (18 ^^^ z)}"
  let w3 : List UInt64 := (mkL 0 (544 ^^^ z))
  IO.println s!"s3230f3: {s3230f3 w3 (2 ^^^ z)} {(toString w3)}"
  IO.println s!"s3230g0: {((s3230g0 (id (Tr.mk 3 (445 ^^^ z))) (44 ^^^ z))).sh}"
  let w1 : Tr := (Tr.mk 1 (444 ^^^ z))
  IO.println s!"s3230g0: {((s3230g0 (id w1) (26 ^^^ z))).sh} {(w1).sh}"
  IO.println s!"s3230g0: {((s3230g0 (id (Tr.mk 3 (163 ^^^ z))) (24 ^^^ z))).sh}"
  let w3 : Tr := (Tr.mk 3 (489 ^^^ z))
  IO.println s!"s3230g0: {((s3230g0 (id w3) (16 ^^^ z))).sh} {(w3).sh}"
  IO.println s!"s3230g1: {((s3230g1 (id (Tr.mk 1 (844 ^^^ z))) (23 ^^^ z))).sh}"
  let w1 : Tr := (Tr.mk 3 (654 ^^^ z))
  IO.println s!"s3230g1: {((s3230g1 (id w1) (30 ^^^ z))).sh} {(w1).sh}"
  IO.println s!"s3230g1: {((s3230g1 (id (Tr.mk 2 (128 ^^^ z))) (3 ^^^ z))).sh}"
  let w3 : Tr := (Tr.mk 3 (602 ^^^ z))
  IO.println s!"s3230g1: {((s3230g1 (id w3) (26 ^^^ z))).sh} {(w3).sh}"

def run3231 (z : UInt64) : IO Unit := do
  IO.println s!"s3231f0: {s3231f0 (mkQ 0 (65 ^^^ z)) (11 ^^^ z)}"
  let w1 : Q := (mkQ 5 (136 ^^^ z))
  IO.println s!"s3231f0: {s3231f0 w1 (48 ^^^ z)} {(w1).sh}"
  IO.println s!"s3231f0: {s3231f0 (mkQ 5 (656 ^^^ z)) (32 ^^^ z)}"
  let w3 : Q := (mkQ 5 (802 ^^^ z))
  IO.println s!"s3231f0: {s3231f0 w3 (12 ^^^ z)} {(w3).sh}"
  IO.println s!"s3231f1: {s3231f1 (mkQ 1 (818 ^^^ z)) (34 ^^^ z)}"
  let w1 : Q := (mkQ 1 (377 ^^^ z))
  IO.println s!"s3231f1: {s3231f1 w1 (21 ^^^ z)} {(w1).sh}"
  IO.println s!"s3231f1: {s3231f1 (mkQ 0 (415 ^^^ z)) (15 ^^^ z)}"
  let w3 : Q := (mkQ 2 (797 ^^^ z))
  IO.println s!"s3231f1: {s3231f1 w3 (48 ^^^ z)} {(w3).sh}"
  IO.println s!"s3231f2: {s3231f2 (My.mk 1 (23 ^^^ z)) (11 ^^^ z)}"
  let w1 : My := (My.mk 2 (185 ^^^ z))
  IO.println s!"s3231f2: {s3231f2 w1 (41 ^^^ z)} {(w1).sh}"
  IO.println s!"s3231f2: {s3231f2 (My.mk 2 (28 ^^^ z)) (12 ^^^ z)}"
  let w3 : My := (My.mk 3 (449 ^^^ z))
  IO.println s!"s3231f2: {s3231f2 w3 (48 ^^^ z)} {(w3).sh}"
  IO.println s!"s3231f3: {s3231f3 (id (Mx.mk 2 (620 ^^^ z))) (21 ^^^ z)}"
  let w1 : Mx := (Mx.mk 2 (225 ^^^ z))
  IO.println s!"s3231f3: {s3231f3 (id w1) (20 ^^^ z)} {(w1).sh}"
  IO.println s!"s3231f3: {s3231f3 (id (Mx.mk 4 (326 ^^^ z))) (11 ^^^ z)}"
  let w3 : Mx := (Mx.mk 4 (565 ^^^ z))
  IO.println s!"s3231f3: {s3231f3 (id w3) (23 ^^^ z)} {(w3).sh}"

def run3232 (z : UInt64) : IO Unit := do
  IO.println s!"s3232f0: {s3232f0 (/-m s3232f0-/copy (mkL 5 (484 ^^^ z))) (22 ^^^ z)}"
  let w1 : List UInt64 := (mkL 3 (771 ^^^ z))
  IO.println s!"s3232f0: {s3232f0 (/-m s3232f0-/copy w1) (6 ^^^ z)} {(toString w1)}"
  IO.println s!"s3232f0: {s3232f0 (/-m s3232f0-/copy (mkL 4 (12 ^^^ z))) (13 ^^^ z)}"
  let w3 : List UInt64 := (mkL 5 (230 ^^^ z))
  IO.println s!"s3232f0: {s3232f0 (/-m s3232f0-/copy w3) (24 ^^^ z)} {(toString w3)}"
  IO.println s!"s3232f1: {s3232f1 (Tr.mk 3 (424 ^^^ z)) (20 ^^^ z)}"
  let w1 : Tr := (Tr.mk 3 (79 ^^^ z))
  IO.println s!"s3232f1: {s3232f1 w1 (8 ^^^ z)} {(w1).sh}"
  IO.println s!"s3232f1: {s3232f1 (Tr.mk 1 (108 ^^^ z)) (25 ^^^ z)}"
  let w3 : Tr := (Tr.mk 2 (834 ^^^ z))
  IO.println s!"s3232f1: {s3232f1 w3 (16 ^^^ z)} {(w3).sh}"
  IO.println s!"s3232f2: {s3232f2 (/-m s3232f2-/copy [Tr.mk 0 (735 ^^^ z), Tr.mk 0 ((735 ^^^ z) + 1), .lf]) (28 ^^^ z)}"
  let w1 : List Tr := [Tr.mk 0 (938 ^^^ z), Tr.mk 0 ((938 ^^^ z) + 1), .lf]
  IO.println s!"s3232f2: {s3232f2 (/-m s3232f2-/copy w1) (45 ^^^ z)} {(toString ((w1).map Tr.sh))}"
  IO.println s!"s3232f2: {s3232f2 (/-m s3232f2-/copy [Tr.mk 2 (514 ^^^ z), Tr.mk 1 ((514 ^^^ z) + 1), .lf]) (36 ^^^ z)}"
  let w3 : List Tr := [Tr.mk 2 (672 ^^^ z), Tr.mk 1 ((672 ^^^ z) + 1), .lf]
  IO.println s!"s3232f2: {s3232f2 (/-m s3232f2-/copy w3) (10 ^^^ z)} {(toString ((w3).map Tr.sh))}"
  IO.println s!"s3232f3: {s3232f3 (Tr.mk 1 (852 ^^^ z)) (24 ^^^ z)}"
  let w1 : Tr := (Tr.mk 0 (636 ^^^ z))
  IO.println s!"s3232f3: {s3232f3 w1 (2 ^^^ z)} {(w1).sh}"
  IO.println s!"s3232f3: {s3232f3 (Tr.mk 0 (920 ^^^ z)) (6 ^^^ z)}"
  let w3 : Tr := (Tr.mk 3 (543 ^^^ z))
  IO.println s!"s3232f3: {s3232f3 w3 (20 ^^^ z)} {(w3).sh}"
  IO.println s!"s3232g0: {((s3232g0 (Tr.mk 3 (697 ^^^ z)) (31 ^^^ z))).sh}"
  let w1 : Tr := (Tr.mk 1 (518 ^^^ z))
  IO.println s!"s3232g0: {((s3232g0 w1 (18 ^^^ z))).sh} {(w1).sh}"
  IO.println s!"s3232g0: {((s3232g0 (Tr.mk 3 (441 ^^^ z)) (38 ^^^ z))).sh}"
  let w3 : Tr := (Tr.mk 0 (148 ^^^ z))
  IO.println s!"s3232g0: {((s3232g0 w3 (16 ^^^ z))).sh} {(w3).sh}"
  IO.println s!"s3232g1: {((s3232g1 (id (Mx.mk 3 (537 ^^^ z))) (36 ^^^ z))).sh}"
  let w1 : Mx := (Mx.mk 4 (530 ^^^ z))
  IO.println s!"s3232g1: {((s3232g1 (id w1) (22 ^^^ z))).sh} {(w1).sh}"
  IO.println s!"s3232g1: {((s3232g1 (id (Mx.mk 3 (361 ^^^ z))) (26 ^^^ z))).sh}"
  let w3 : Mx := (Mx.mk 2 (699 ^^^ z))
  IO.println s!"s3232g1: {((s3232g1 (id w3) (27 ^^^ z))).sh} {(w3).sh}"

def run3233 (z : UInt64) : IO Unit := do
  IO.println s!"s3233f0: {s3233f0 (id (mkP 4 (967 ^^^ z))) (26 ^^^ z)}"
  let w1 : P := (mkP 4 (286 ^^^ z))
  IO.println s!"s3233f0: {s3233f0 (id w1) (31 ^^^ z)} {(w1).sh}"
  IO.println s!"s3233f0: {s3233f0 (id (mkP 3 (871 ^^^ z))) (25 ^^^ z)}"
  let w3 : P := (mkP 1 (9 ^^^ z))
  IO.println s!"s3233f0: {s3233f0 (id w3) (33 ^^^ z)} {(w3).sh}"
  IO.println s!"s3233f1: {s3233f1 (My.mk 2 (900 ^^^ z)) (23 ^^^ z)}"
  let w1 : My := (My.mk 2 (463 ^^^ z))
  IO.println s!"s3233f1: {s3233f1 w1 (7 ^^^ z)} {(w1).sh}"
  IO.println s!"s3233f1: {s3233f1 (My.mk 2 (724 ^^^ z)) (12 ^^^ z)}"
  let w3 : My := (My.mk 2 (241 ^^^ z))
  IO.println s!"s3233f1: {s3233f1 w3 (12 ^^^ z)} {(w3).sh}"
  IO.println s!"s3233f2: {s3233f2 (mkL 3 (552 ^^^ z)) (35 ^^^ z)}"
  let w1 : List UInt64 := (mkL 0 (379 ^^^ z))
  IO.println s!"s3233f2: {s3233f2 w1 (37 ^^^ z)} {(toString w1)}"
  IO.println s!"s3233f2: {s3233f2 (mkL 5 (104 ^^^ z)) (44 ^^^ z)}"
  let w3 : List UInt64 := (mkL 3 (5 ^^^ z))
  IO.println s!"s3233f2: {s3233f2 w3 (28 ^^^ z)} {(toString w3)}"
  IO.println s!"s3233g0: {((s3233g0 (Tr.mk 3 (219 ^^^ z)) (22 ^^^ z))).sh}"
  let w1 : Tr := (Tr.mk 0 (658 ^^^ z))
  IO.println s!"s3233g0: {((s3233g0 w1 (21 ^^^ z))).sh} {(w1).sh}"
  IO.println s!"s3233g0: {((s3233g0 (Tr.mk 0 (255 ^^^ z)) (10 ^^^ z))).sh}"
  let w3 : Tr := (Tr.mk 1 (426 ^^^ z))
  IO.println s!"s3233g0: {((s3233g0 w3 (22 ^^^ z))).sh} {(w3).sh}"
  IO.println s!"s3233g1: {((s3233g1 (Tr.mk 2 (583 ^^^ z)) (25 ^^^ z))).sh}"
  let w1 : Tr := (Tr.mk 0 (216 ^^^ z))
  IO.println s!"s3233g1: {((s3233g1 w1 (1 ^^^ z))).sh} {(w1).sh}"
  IO.println s!"s3233g1: {((s3233g1 (Tr.mk 1 (851 ^^^ z)) (29 ^^^ z))).sh}"
  let w3 : Tr := (Tr.mk 3 (263 ^^^ z))
  IO.println s!"s3233g1: {((s3233g1 w3 (40 ^^^ z))).sh} {(w3).sh}"

def run3234 (z : UInt64) : IO Unit := do
  IO.println s!"s3234f0: {s3234f0 (mkL 2 (290 ^^^ z)) (9 ^^^ z)}"
  let w1 : List UInt64 := (mkL 5 (143 ^^^ z))
  IO.println s!"s3234f0: {s3234f0 w1 (43 ^^^ z)} {(toString w1)}"
  IO.println s!"s3234f0: {s3234f0 (mkL 0 (852 ^^^ z)) (23 ^^^ z)}"
  let w3 : List UInt64 := (mkL 5 (592 ^^^ z))
  IO.println s!"s3234f0: {s3234f0 w3 (25 ^^^ z)} {(toString w3)}"
  IO.println s!"s3234f1: {s3234f1 (id (mkL 4 (15 ^^^ z))) (27 ^^^ z)}"
  let w1 : List UInt64 := (mkL 2 (832 ^^^ z))
  IO.println s!"s3234f1: {s3234f1 (id w1) (24 ^^^ z)} {(toString w1)}"
  IO.println s!"s3234f1: {s3234f1 (id (mkL 2 (759 ^^^ z))) (6 ^^^ z)}"
  let w3 : List UInt64 := (mkL 4 (752 ^^^ z))
  IO.println s!"s3234f1: {s3234f1 (id w3) (31 ^^^ z)} {(toString w3)}"
  IO.println s!"s3234g0: {((s3234g0 (id (Tr.mk 1 (6 ^^^ z))) (19 ^^^ z))).sh}"
  let w1 : Tr := (Tr.mk 0 (697 ^^^ z))
  IO.println s!"s3234g0: {((s3234g0 (id w1) (13 ^^^ z))).sh} {(w1).sh}"
  IO.println s!"s3234g0: {((s3234g0 (id (Tr.mk 2 (723 ^^^ z))) (32 ^^^ z))).sh}"
  let w3 : Tr := (Tr.mk 3 (956 ^^^ z))
  IO.println s!"s3234g0: {((s3234g0 (id w3) (1 ^^^ z))).sh} {(w3).sh}"

@[expect flags "--runtime" "lean", memcap 1 G]
def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  run3230 z
  let a : Nat := 0
  run3230 z
  let b : Nat := 0
  IO.println s!"s3230 leak {(b : Int) - a}"
  run3231 z
  let a : Nat := 0
  run3231 z
  let b : Nat := 0
  IO.println s!"s3231 leak {(b : Int) - a}"
  run3232 z
  let a : Nat := 0
  run3232 z
  let b : Nat := 0
  IO.println s!"s3232 leak {(b : Int) - a}"
  run3233 z
  let a : Nat := 0
  run3233 z
  let b : Nat := 0
  IO.println s!"s3233 leak {(b : Int) - a}"
  run3234 z
  let a : Nat := 0
  run3234 z
  let b : Nat := 0
  IO.println s!"s3234 leak {(b : Int) - a}"
