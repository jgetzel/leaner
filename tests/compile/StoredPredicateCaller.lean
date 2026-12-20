import tests.compile.StoredPredicateLib

def main (args : List String) : IO Unit := do
  let k := args[1]!.toNat!
  let n := args[2]!.toNat!
  let e : Env := ⟨⟨(Array.range k).map (fun i => (i % 2).toUInt8), 12⟩, 0⟩
  match args.head! with
  | "flat" =>
    for r in prepareReads #[⟨#[⟨1, 0⟩], #[], false⟩] do IO.println (repr (flatScan e r n))
  | "unknown" =>
    let r : Run := ⟨fun e =>
      if e.row == n.toUInt64 + e.flags.rev && e.flags.bits.back? == some 1 then .error "stop"
      else .ok (e.row ≤ k.toUInt64)⟩
    IO.println (repr (scan e r n))
  | mode =>
    let rs := prepare #[⟨#[⟨150, 2⟩], #[⟨80, 4⟩], mode == "split"⟩]
    for r in rs do IO.println (repr (scan e r n))
