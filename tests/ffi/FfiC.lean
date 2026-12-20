opaque BoxPtr : NonemptyType
def Box := BoxPtr.type
instance : Nonempty Box := BoxPtr.property

@[extern "ffi_box_new"] opaque Box.new (v : UInt64) (held : Array String) : IO Box
@[extern "ffi_box_get"] opaque Box.get (b : @& Box) : UInt64
@[extern "ffi_box_apply"] opaque Box.apply (b : @& Box) (f : UInt64 → UInt64) : UInt64
@[extern "ffi_fail"] opaque ffiFail (msg : @& String) : IO Unit
@[extern "ffi_live"] opaque ffiLive : Unit → UInt64
@[extern "ffi_bits"] opaque ffiBits (d : Float) : UInt64

def main1 : IO Unit := do
  let b ← Box.new 41 #["a", "b"]
  IO.println s!"get {b.get}"
  IO.println s!"apply {b.apply (· * 2 + 1)}"
  let k := 7
  IO.println s!"apply2 {b.apply (fun x => x + k)}"
  let b2 ← Box.new 5 #["c"]
  IO.println s!"get2 {b2.get}"
  try ffiFail "boom" catch e => IO.println s!"caught {e}"
  IO.println s!"live {ffiLive ()}"
  IO.println s!"bits {ffiBits (Float.ofBits 0x7ff0000000000002)} {ffiBits (Float.ofBits 0x3ff8000000000000)}"

@[extern "ffi_each_count"] opaque eachCount : Unit → UInt64
@[extern "ffi_apply_parts"] opaque applyParts (f : Nat → Nat → Nat → Nat) : Nat
@[extern "ffi_apply_over"] opaque applyOver (f : Nat → Nat → Nat) : Nat
@[extern "ffi_apply_many"] opaque applyMany (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) : Nat
structure Adder where
  f : Nat → Nat → Nat
instance : Inhabited Adder := ⟨⟨fun _ _ => 0⟩⟩
@[extern "ffi_mk_adder"] opaque mkAdder (k : Nat) : Adder
@[extern "ffi_apply_objs"] opaque applyObjs (f : String → String → Array String → String) (o : String → String → String)
  (m : String → String → String → String → String → String → String → String → String → String → String → String → String → String →
    String → String → String → String → String) : String
@[noinline] def objs3 (p : String) : String → String → Array String → String := fun a b xs => p ++ a ++ b ++ xs.foldl (· ++ ·) ""
@[noinline] def objsOver (p a : String) : String → String := if a.length % 2 == 0 then (fun b => p ++ a ++ b) else (· ++ a ++ p)
@[noinline] def objs18 (p a b c d e f g h i j k l m n o q r s : String) : String :=
  p ++ a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i ++ j ++ k ++ l ++ m ++ n ++ o ++ q ++ r ++ s
@[extern "ffi_on_thread"] opaque onThread (f : Nat → Nat) (x : @& Nat) : Nat
@[extern "ffi_once"] opaque ffiOnce : Unit → String

@[noinline] def pick (a : Nat) : Nat → Nat := if a > 3 then (· + a) else (· * 2)
@[noinline] def many (a b c d e f g h i j k l m n o p q r : Nat) : Nat :=
  a + 2*b + 3*c + 4*d + 5*e + 6*f + 7*g + 8*h + 9*i + 10*j + 11*k + 12*l + 13*m + 14*n + 15*o + 16*p + 17*q + 18*r

unsafe def main2 : IO Unit := do
  let b ← Box.new 3 #["x"]
  let b ← Runtime.markMultiThreaded b
  IO.println s!"mt each {eachCount ()} get {b.get}"
  let b ← Runtime.markPersistent b
  IO.println s!"persistent each {eachCount ()} get {b.get}"
  let s := 100
  IO.println s!"parts {applyParts (fun x y z => x * 100 + y * 10 + z + s)}"
  IO.println s!"over {applyOver pick}"
  IO.println s!"many {applyMany many}"
  let add := (mkAdder 1000).f
  IO.println s!"adder {add 20 3} {(add 40) 5} {[1, 2, 3].map (add 7)} {[(1, 2), (3, 4)].map fun (x, y) => add x y}"
  let pre := "pre" ++ toString (eachCount ())
  IO.println s!"objs {applyObjs (objs3 pre) (objsOver pre) (objs18 pre)}"
  let k2 := 3
  IO.println s!"thread {onThread (fun x => (List.range x).foldl (· + · * k2) 0) 40}"
  IO.println s!"once {ffiOnce ()}"

unsafe def mainU : IO Unit := do
  main1
  main2

@[implemented_by mainU] def mainS : IO Unit := pure ()
def main : IO Unit := mainS
