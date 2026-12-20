module

public import Std.Data.HashMap

public def countBig (m : Std.HashMap Nat String) : Nat := m.fold (fun n _ v => if v.length > 2 then n + 1 else n) 0

public def scaled (n : Nat) : Float := Float.ofScientific n true 2

initialize seed : IO.Ref Nat ← IO.mkRef 7
