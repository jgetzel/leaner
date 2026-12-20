import Leaner.Annot.Expect
structure P where
  words : Array UInt64
  ok : words.size < 1000

instance : Inhabited P := ⟨⟨#[], by simp⟩⟩

@[noinline] def sq (p : P) : Array UInt64 := p.words.map fun w => w * w + 1

def checkChain (chain : Array P) (n : Nat) : Bool :=
  chain.size == n + 1 &&
    (List.range n).all fun k =>
      match chain[k]?, chain[k + 1]? with
      | some prev, some curr => curr.words == sq prev
      | _, _ => false

def mk (w : Array UInt64) : P := ⟨if w.size < 1000 then w else #[], by split <;> simp_all⟩

@[expect hout "." under "--report --only conv-loop" × 0]
def main (args : List String) : IO Unit := do
  let n := 20 + args.length
  let chain := (List.range (n + 1)).foldl (fun (acc : Array P) _ =>
    acc.push (mk (if acc.size = 0 then #[1, 2, 3] else sq acc[acc.size - 1]!))) #[]
  IO.println (checkChain chain n)
