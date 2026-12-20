def nul : String := String.singleton (Char.ofNat 0)

def words : List String := ["", "a", "ab", "abc", "b", "é", "éa", "aé", "日本", "日本語", "😀", nul ++ "x", "x" ++ nul]

def sets (s : String) : List String :=
  [0, 1, 2, 3, 4, 7].flatMap fun i => ['z', 'é', '日', '😀'].map fun c => s.set ⟨i⟩ c

@[noinline] def mapChars (s : String) : String :=
  s.map fun c => Char.ofNat (c.toNat + 1)

def edits (s : String) : List (List Nat × Nat × Nat) :=
  let changed := [0, 1, 2, 3, 5, 6, 9, 10, s.utf8ByteSize, 18446744073709551617].flatMap fun i =>
    [Char.ofNat 0, 'x', 'ü', '本', '🙃'].map fun c => String.Pos.Raw.set s ⟨i⟩ c
  (changed ++ [s]).map fun t => (t.toList.map Char.toNat, t.length, t.utf8ByteSize)

def walk (s : String) : List (Nat × Char) := Id.run do
  let mut out := []
  let mut p : String.Pos.Raw := 0
  while p.byteIdx < s.utf8ByteSize do
    out := (p.byteIdx, s.get p) :: out
    p := s.next p
  return out.reverse

def usizes : List USize := [0, 1, 9, 10, 11, 99, 100, 12345, 1000000007, 4294967295, 4294967296, 10000000000000000000, 18446744073709551615]

def pushes (n : Nat) : Array Nat × Array Nat := Id.run do
  let mut a : Array Nat := #[]
  let mut b := a
  for i in [0:n] do
    a := a.push i
    if i % 5 == 0 then b := a
  return (a, b.push 99)

def shared (xs : Array String) : Array String := (xs.push "x", xs.push "y").1

def copies (n : Nat) : List String := Id.run do
  let s := (String.mk (List.replicate n 'q')).markLinear
  let t := s.push 'é'
  let u := (s ++ "日本").push '😀'
  let b : ByteArray := (List.range n).foldl (fun b i => b.push i.toUInt8) ByteArray.empty
  let b2 := b.set! 0 7
  let bm := b.markLinear
  let bm2 := (bm.push 1).push 2
  let f : FloatArray := (List.range n).foldl (fun f i => f.push i.toUInt64.toFloat) FloatArray.empty
  let f2 := f.set! 1 (5 : UInt64).toFloat
  let fm := f.markLinear
  let fm2 := fm.push (9 : UInt64).toFloat
  let fs (x : FloatArray) : String := Id.run do
    let mut out := ""
    for i in [0:x.size] do out := out ++ toString (x.get! i).toUInt64 ++ ","
    return out
  let bs (x : ByteArray) : String := Id.run do
    let mut out := ""
    for i in [0:x.size] do out := out ++ toString (x.get! i) ++ ","
    return out
  let a : Array String := (Array.range n).map toString
  let a2 := a.set! 0 "z"
  let am := a.markLinear
  let am2 := (am.push "p").set! 1 "w"
  let mut g : Array String := #[].markLinear
  for i in [0:n] do g := g.push (toString i)
  let mut v : String := "".markLinear
  let mut vb : ByteArray := ByteArray.empty.markLinear
  let mut vf : FloatArray := FloatArray.empty.markLinear
  for i in [0:n] do
    v := v.push 'é'
    vb := vb.push i.toUInt8
    vf := vf.push i.toUInt64.toFloat
  return [s, t, u, bs b, bs b2, bs bm2, fs f, fs f2, fs fm2, toString a, toString a2, toString am2, toString g, v, bs vb, fs vf, toString (s.length, t.length, u.length)]

def main (args : List String) : IO UInt32 := do
  if let ["map", s] := args then
    IO.println (mapChars s)
    return 0
  IO.println (edits ("aé日😀" ++ nul ++ toString args.length))
  IO.println (words.map fun s => (words.map fun t => (if s == t then "=" else if s < t then "<" else ">")))
  IO.println ((words.map sets).map (·.map String.length))
  IO.println ((words.map sets).map (·.map String.utf8ByteSize))
  IO.println (words.map sets)
  IO.println (words.map walk)
  IO.println (String.mk ['a', 'é', '日', '😀'])
  IO.println (usizes.map USize.repr)
  IO.println (usizes.map fun n => toString n.toNat)
  IO.println (pushes 100)
  IO.println (shared #["a", "b", "c"])
  IO.println (copies 3)
  IO.println (copies 40)
  IO.println (args.map fun a => (a, a.length, a.utf8ByteSize, a.toList.map Char.toNat))
  if args.head? == some "fail" then throw (IO.userError "free-str failure")
  return 3
