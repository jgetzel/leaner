module

public import Hpl.Front.IR.Ty

public section

namespace Hpl

private def scientificBits? [BEq β] (convert : Nat → Bool → Nat → β) (known : α → Option Lit)
    (m s e : α) : Option β := do
  let .nat m ← known m | none
  let .nat e ← known e | none
  if let some (.bool sign) := known s then return convert m sign e
  guard (e ≤ 4096)
  let bits := convert m true e
  guard (bits == convert m false e)
  return bits

def foldFloatLiteral? (f : Lean.Name) (args : Array α) (known : α → Option Lit) : Option (Ty × Lit) := do
  match args with
  | #[m, s, e] =>
    if f == ``Float.ofScientific then
      return (.f64, .f64 (← scientificBits? (fun m s e => (Float.ofScientific m s e).toBits) known m s e))
    if f == ``Float32.ofScientific then
      return (.f32, .f32 (← scientificBits? (fun m s e => (Float32.ofScientific m s e).toBits) known m s e))
    none
  | #[n] =>
    let .nat n ← known n | none
    if f == ``Float.ofNat then return (.f64, .f64 (Float.ofNat n).toBits)
    if Prim.convOp? f == some (.nat, .f32) then return (.f32, .f32 (Float32.ofNat n).toBits)
    none
  | _ => none

end Hpl
