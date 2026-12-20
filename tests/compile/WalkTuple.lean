import Leaner.Annot.Expect
structure P where
  x : UInt32
  y : UInt32
  deriving Inhabited

def mkPts (n : Nat) : Array P := (Array.range n).map fun i => { x := (i * 37 % 101).toUInt32, y := (i * 53 % 97).toUInt32 }

@[noinline, expect emitted,
  explain "walks" "*fold._at_.quads.spec_0" "tupled" "4",
  c "_hpl__walk4" in "quads(\\._hpl)?$"]
def quads (pts : Array P) (ids : Array Nat) (mx my : UInt32) : Array Nat × Array Nat × Array Nat × Array Nat :=
  let quad (right down : Bool) := ids.filter fun i => (pts[i]!.x >= mx) == right && (pts[i]!.y >= my) == down
  (quad false false, quad true false, quad false true, quad true true)

inductive T where
  | leaf (ids : Array Nat)
  | node (a b c d : T)

@[expect emitted,
  explain "walks" "*fold._at_.quads.spec_0" "tupled" "4"]
def T.build (pts : Array P) (ids : Array Nat) (x0 y0 x1 y1 : UInt32) : Nat → T
  | 0 => .leaf ids
  | fuel + 1 =>
    if ids.size <= 4 then .leaf ids else
    let mx := (x0 + x1) / 2
    let my := (y0 + y1) / 2
    let quad (right down : Bool) := ids.filter fun i => (pts[i]!.x >= mx) == right && (pts[i]!.y >= my) == down
    .node (build pts (quad false false) x0 y0 mx my fuel) (build pts (quad true false) mx y0 x1 my fuel)
          (build pts (quad false true) x0 my mx y1 fuel) (build pts (quad true true) mx my x1 y1 fuel)

def T.sum : T → Nat
  | .leaf ids => ids.foldl (fun s i => s * 31 + i) 7
  | .node a b c d => ((a.sum * 3 + b.sum) * 5 + c.sum) * 7 + d.sum

@[noinline, expect emitted,
  explain "walks" "*fold._at_.sums.spec_0" "tupled" "2"]
def sums (pts : Array P) (ids : Array Nat) : Nat × Nat :=
  let s (w : Nat) := ids.foldl (fun acc i => acc + w * pts[i]!.x.toNat) 0
  (s 3, s 5)

@[noinline, expect emitted,
  explain "walks" "*" "tupled" × 0]
def twoMsgs (pts : Array P) (ids : Array Nat) (xs : List Nat) : Array Nat × Array Nat :=
  let q (b : Bool) := ids.filter fun i => if b then pts[i]!.x >= 50 else i + xs.head! > 60
  (q true, q false)

@[noinline, expect emitted,
  explain "walks" "*" "tupled" × 0]
def between (pts : Array P) (ids : Array Nat) (xs : List Nat) : Nat × Array Nat × Array Nat :=
  let q (b : Bool) := ids.filter fun i => (pts[i]!.x >= 50) == b
  let a := q false
  let h := xs.head!
  let c := q true
  (h, a, c)

def sumA (a : Array Nat) : Nat := a.foldl (fun s i => s * 7 + i) 1

@[expect exec err "PANIC|panic"]
def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 60
  let pts := mkPts n
  let ids := (Array.range (n + 4)).map fun i => (i * 7) % (n + 4)
  let (a, b, c, d) := quads pts ids 50 48
  IO.println s!"quads {a.size} {b.size} {c.size} {d.size} {sumA a} {sumA b} {sumA c} {sumA d}"
  IO.println s!"build {(T.build pts ids 0 0 101 97 5).sum}"
  let (s3, s5) := sums pts ids
  IO.println s!"sums {s3} {s5}"
  let (t1, t2) := twoMsgs pts ids []
  IO.println s!"twoMsgs {sumA t1} {sumA t2}"
  let (h, b1, b2) := between pts ids []
  IO.println s!"between {h} {sumA b1} {sumA b2}"
