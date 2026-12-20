structure Cfg where
  name : String
  k : UInt64
  w : Float

@[noinline] def addThree (a b c : UInt64) : UInt64 := a + b + c
@[noinline] def scale (n : Nat) (x : UInt8) (f : Float) : Float := f * n.toFloat + x.toFloat
@[noinline] def lenOf (s : @& String) (k : Nat) : Nat := s.length + k
@[noinline] def hApply (f : UInt64 → UInt64) (x : UInt64) : UInt64 := f (f x)
@[noinline] def hApplyF (f : Float → Float) (x : Float) : Float := f x
@[noinline] def hApplyB (f : UInt64 → Bool) (x : UInt64) : Bool := f x
@[noinline] def hApplyN (f : Nat → String → Nat) (n : Nat) (s : String) : Nat := f (f n s) s

@[noinline] def strs (n : Nat) : String :=
  "plain" ++ " \"q\" \\ \n\t" ++ "??= ??/ ?" ++ "héllo ∀ 😀" ++ "" ++ toString n
@[noinline] def strLen (n : Nat) : Nat := (strs n).length * 100 + (strs n).utf8ByteSize
@[noinline] def strEq (n : Nat) : Bool := strs n == "plain" || (strs n).startsWith "plain \"q\""
@[noinline] def cfg (k : UInt64) : Cfg := { name := "cfg-" ++ toString k, k, w := 2.5 }
@[noinline] def cfgShow (c : Cfg) : String := c.name ++ "/" ++ toString c.k ++ "/" ++ toString c.w.toBits

@[noinline] def papScalar (a x : UInt64) : UInt64 := hApply (addThree a 1) x
@[noinline] def papFloat (n : Nat) (x : Float) : Float := hApplyF (scale n 3) x
@[noinline] def papBool (a x : UInt64) : Bool := hApplyB (fun y => y + a == 9) x
@[noinline] def papBorrow (s : String) (n : Nat) : Nat := hApplyN (fun a _ => a + lenOf s 1) n "z"
@[noinline] def papLib (n : Nat) : Nat := hApplyN (fun a b => Nat.add a b.length) n "abc"
@[noinline] def prefixInput (n : Nat) : (String → String) × String := (String.append "x", toString n)
@[noinline] def papExt (n : Nat) : String :=
  let p := prefixInput n
  hApplyS p.1 p.2
where hApplyS (f : String → String) (s : String) : String := f (f s)
structure Op where
  f : UInt64 → UInt64
  tag : String
@[noinline] def mkOp (a : UInt64) : Op := { f := addThree a 2, tag := "op" ++ toString a }
@[noinline] def runOp (o : Op) (x : UInt64) : String := o.tag ++ ":" ++ toString (o.f (o.f x))
@[noinline] def runOps (a x : UInt64) : String := runOp (mkOp a) x
@[noinline] def pickOp (b : Bool) : UInt64 → UInt64 → UInt64 := if b then addThree 1 else addThree 2
@[noinline] def over (b : Bool) (x y : UInt64) : UInt64 := pickOp b x y

def idN {α : Type} : Nat → α → α
  | 0, f => f
  | n + 1, f => idN n f
@[noinline] def over2 (a x : UInt64) : UInt64 := idN 2 (addThree a 7) x + (idN 1 hApply) (addThree x 1) a

def table : Array UInt64 := #[3, 5, 7, 11]
def label : String := "table of " ++ toString table.size
@[noinline] def useConsts (i : UInt64) : String := label ++ ":" ++ toString table[i.toNat % 4]!

@[noinline] def over3 (a x : UInt64) : UInt64 :=
  let pr := idN 1 ((some "k" : Option String), a.toNat % 7)
  (idN 1 hApply) (addThree x 2) a + ((match pr.1 with | some p => p.length | none => 2) + pr.2).toUInt64

def main (args : List String) : IO Unit := do
  let z := args.length.toUInt64
  for n in [0, 1, 12345] do
    IO.println s!"{strs n} {strLen n} {strEq n} {cfgShow (cfg (z + n.toUInt64))}"
  for (a, x) in [(1, 2), (z, 3), (0xFFFFFFFFFFFFFFFF, 9)] do
    IO.println s!"{papScalar a x} {papBool a x} {runOps a x} {over true a x} {over false a x} {over2 a x} {over3 a x}"
  IO.println s!"{(papFloat 3 2.0).toBits} {papBorrow "héllo" 4} {papLib 10} {papExt 7}"
  for i in [0, 1, 5] do IO.println (useConsts (i + z))
