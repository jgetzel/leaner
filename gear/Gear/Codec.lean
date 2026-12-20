module


public section

namespace Gear.Codec

@[expose] def Dec (α : Type) : Type := ByteArray → Nat → Option (α × Nat)

namespace Dec

@[inline] protected def pure (x : α) : Dec α := fun _ i => some (x, i)

@[inline] protected def bind (d : Dec α) (f : α → Dec β) : Dec β := fun b i =>
  match d b i with
  | some (x, j) => f x b j
  | none => none

instance : Monad Dec where
  pure := Dec.pure
  bind := Dec.bind

@[inline] def fail : Dec α := fun _ _ => none

end Dec

class Codec (α : Type) where
  put : α → ByteArray → ByteArray
  get : Nat → Dec α

@[inline, irreducible] def seq (p q : ByteArray → ByteArray) : ByteArray → ByteArray := fun b => q (p b)

scoped infixr:60 " ≫ " => seq

@[inline] private def getByte : Dec UInt8 := fun b i => if h : i < b.size then some (b[i], i + 1) else none

def putNat (n : Nat) (b : ByteArray) : ByteArray :=
  if n < 128 then b.push n.toUInt8 else putNat (n / 128) (b.push (n % 128 + 128).toUInt8)
termination_by n
decreasing_by omega

def getNatGo (b : ByteArray) (i acc m : Nat) : Option (Nat × Nat) :=
  if h : i < b.size then
    let v := b[i].toNat
    if v < 128 then some (acc + v * m, i + 1) else getNatGo b (i + 1) (acc + (v - 128) * m) (m * 128)
  else none
termination_by b.size - i

@[inline] def getNat : Dec Nat := fun b i => getNatGo b i 0 1

@[inline] def getBytes (n : Nat) : Dec ByteArray := fun b i =>
  if i + n ≤ b.size then some (b.extract i (i + n), i + n) else none

@[inline] def putTag (t : Nat) (b : ByteArray) : ByteArray := b.push t.toUInt8

@[inline] def getTag : Dec Nat := fun b i => if h : i < b.size then some (b[i].toNat, i + 1) else none

instance : Codec Nat := ⟨putNat, fun _ => getNat⟩

instance : Codec Bool where
  put x := putTag (if x then 1 else 0)
  get _ := do
    match ← getTag with
    | 0 => pure false
    | 1 => pure true
    | _ => Dec.fail

instance : Codec Unit := ⟨fun _ b => b, fun _ => pure ()⟩

instance : Codec UInt8 := ⟨fun x => putNat x.toNat, fun _ => do return UInt8.ofNat (← getNat)⟩
instance : Codec UInt16 := ⟨fun x => putNat x.toNat, fun _ => do return UInt16.ofNat (← getNat)⟩
instance : Codec UInt32 := ⟨fun x => putNat x.toNat, fun _ => do return UInt32.ofNat (← getNat)⟩
instance : Codec UInt64 := ⟨fun x => putNat x.toNat, fun _ => do return UInt64.ofNat (← getNat)⟩

private instance : Codec Float := ⟨fun x => putNat x.toBits.toNat, fun _ => do return Float.ofBits (UInt64.ofNat (← getNat))⟩

instance : Codec String where
  put s b := putNat s.toByteArray.size b ++ s.toByteArray
  get _ := do
    let n ← getNat
    let x ← getBytes n
    match String.fromUTF8? x with
    | some s => pure s
    | none => Dec.fail

@[inline] def putList (p : α → ByteArray → ByteArray) (xs : List α) (b : ByteArray) : ByteArray :=
  xs.foldl (fun b x => p x b) (putNat xs.length b)

def getMany (g : Dec α) : Nat → List α → Dec (List α)
  | 0, acc => pure acc.reverse
  | k + 1, acc => do getMany g k ((← g) :: acc)

@[inline] def getList (g : Dec α) : Dec (List α) := do getMany g (← getNat) []

@[inline] def putArray (p : α → ByteArray → ByteArray) (xs : Array α) (b : ByteArray) : ByteArray :=
  xs.foldl (fun b x => p x b) (putNat xs.size b)

def getManyA (g : Dec α) : Nat → Array α → Dec (Array α)
  | 0, acc => pure acc
  | k + 1, acc => do getManyA g k (acc.push (← g))

@[inline] def getArray (g : Dec α) : Dec (Array α) := do getManyA g (← getNat) #[]

@[inline] def putOption (p : α → ByteArray → ByteArray) : Option α → ByteArray → ByteArray
  | none, b => putTag 0 b
  | some x, b => p x (putTag 1 b)

@[inline] def getOption (g : Dec α) : Dec (Option α) := do
  match ← getTag with
  | 0 => pure none
  | 1 => return some (← g)
  | _ => Dec.fail

@[inline] def putPair (p : α → ByteArray → ByteArray) (q : β → ByteArray → ByteArray) (x : α × β) (b : ByteArray) : ByteArray :=
  q x.2 (p x.1 b)

@[inline] def getPair (g : Dec α) (h : Dec β) : Dec (α × β) := do return (← g, ← h)

instance [Codec α] : Codec (List α) := ⟨putList Codec.put, fun n => getList (Codec.get n)⟩
instance [Codec α] : Codec (Array α) := ⟨putArray Codec.put, fun n => getArray (Codec.get n)⟩
instance [Codec α] : Codec (Option α) := ⟨putOption Codec.put, fun n => getOption (Codec.get n)⟩
instance [Codec α] [Codec β] : Codec (α × β) := ⟨putPair Codec.put Codec.put, fun n => getPair (Codec.get n) (Codec.get n)⟩

instance [Codec ε] [Codec α] : Codec (Except ε α) where
  put
    | .error x0 => seq (putTag 0) (Codec.put x0)
    | .ok x0 => seq (putTag 1) (Codec.put x0)
  get n := getTag >>= fun t => match t with
    | 0 => do let x0 ← Codec.get n; pure (.error x0)
    | 1 => do let x0 ← Codec.get n; pure (.ok x0)
    | _ => Dec.fail

instance : Codec Int where
  put
    | .ofNat n => seq (putTag 0) (putNat n)
    | .negSucc n => seq (putTag 1) (putNat n)
  get _ := getTag >>= fun t => match t with
    | 0 => do return .ofNat (← getNat)
    | 1 => do return .negSucc (← getNat)
    | _ => Dec.fail

instance : Codec ByteArray where
  put x b := putNat x.size b ++ x
  get _ := do let k ← getNat; getBytes k

def putName : Lean.Name → ByteArray → ByteArray
  | .anonymous, b => putTag 0 b
  | .str p s, b => putName p (Codec.put s (putTag 1 b))
  | .num p k, b => putName p (putNat k (putTag 2 b))

@[inline] def getNameK (rec : Dec Lean.Name) (t : Nat) : Dec Lean.Name :=
  match t with
  | 0 => pure .anonymous
  | 1 => do let s ← Codec.get 0; return .str (← rec) s
  | 2 => do let k ← getNat; return .num (← rec) k
  | _ => Dec.fail

def getName : Nat → Dec Lean.Name
  | 0 => Dec.fail
  | n + 1 => getTag >>= getNameK (getName n)

instance : Codec Lean.Name := ⟨putName, getName⟩

def encode [Codec α] (x : α) : ByteArray := Codec.put x .empty

def decode [Codec α] (b : ByteArray) : Option α :=
  match Codec.get b.size b 0 with
  | some (x, j) => if j = b.size then some x else none
  | none => none

end Gear.Codec
