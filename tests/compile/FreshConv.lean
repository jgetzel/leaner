import Leaner.Annot.Expect
def pow (n : Nat) (acc : Array UInt64) (b : Array UInt64) : Array UInt64 :=
  match n with
  | 0 => acc
  | k + 1 =>
    let t := Array.replicate (b.size + 2) (0 : UInt64)
    let t := t.set! 0 (b.toList.foldl (fun x y => x + y) 1)
    pow k (Array.zipWith (· + ·) acc t) (b.push (t.size.toUInt64))

def lll (n : Nat) (acc : Array Int) : Array Int :=
  match n with
  | 0 => acc
  | k + 1 =>
    let t : Array Int := Array.emptyWithCapacity (acc.size + 2)
    let t := (acc.toList.foldl (fun (t : Array Int) y => t.push (y + 1)) t).push k
    lll k t

@[expect hout "from=prim:Array\\.(replicate|emptyWithCapacity|mkEmpty)" under "--report --json --only conv-loop" × 0]
def main (args : List String) : IO Unit := do
  let n := (args.headD "5").toNat!
  IO.println (pow n #[1, 2] #[3, 4]).toList
  IO.println (lll n #[1, 2]).toList
