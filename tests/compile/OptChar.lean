import Leaner.Annot.Expect
@[extern "hpl_live_blocks"] opaque liveBlocks : IO Nat

@[noinline, expect decl,
  c "= hpl_v[0-9]*_unboxm\\(x_[0-9]*\\);$" ≥ 2,
  noc "= hpl_v[0-9]*_unbox\\(x_[0-9]*\\);$",
  c "lean_unbox_uint64\\(lean_ctor_get\\(o, 0\\)\\);$" "^hpl_dec\\(lean_ctor_get\\(o, 0\\)\\);$"]
def count (s : String) : Nat := Id.run do
  let mut p := s.startPos
  let mut n := 0
  let mut go := true
  while go do
    match p.get? with
    | some c => n := n + c.toNat; p := p.next!
    | none => go := false
  return n

@[noinline, expect decl] def sum (f : UInt64 → Option UInt64) (n : Nat) : UInt64 := Id.run do
  let mut a : UInt64 := 0
  for i in [0:n] do
    match f i.toUInt64 with
    | some v => a := a + v
    | none => a := a + 1
  return a

def half (x : UInt64) : Option UInt64 := if x % 3 == 0 then none else some (x / 2 + 0xffffffff00000000)

@[expect flags "--runtime" "lean", run, out last "^leak [0-9-]* 0$"] def main (args : List String) : IO Unit := do
  let d := args.length
  IO.println s!"{count ("hello, wörld".pushn ' ' d)} {count ("".pushn ' ' d)} {sum half (100 + d)}"
  let a ← liveBlocks
  IO.println s!"{count ("a,b,\"c d\",é".pushn ' ' d)} {sum half (1000 + d)}"
  let b ← liveBlocks
  IO.println s!"{count ("a,b,\"c d\",é".pushn '.' d)} {sum half (1001 + d)}"
  let c ← liveBlocks
  IO.println s!"leak {(b : Int) - a} {(c : Int) - b}"
