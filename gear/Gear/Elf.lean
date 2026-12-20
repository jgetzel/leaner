module

public section

namespace Gear.Elf

structure Obj where
  name : String
  defs : Array String
  undefs : Array (String × Bool)
  deriving Inhabited

private def u8 (b : ByteArray) (i : Nat) : Nat := (b.get! i).toNat
private def u16 (b : ByteArray) (i : Nat) : Nat := u8 b i + u8 b (i + 1) * 0x100
private def u32 (b : ByteArray) (i : Nat) : Nat := u16 b i + u16 b (i + 2) * 0x10000
private def u64 (b : ByteArray) (i : Nat) : Nat := u32 b i + u32 b (i + 4) * 0x100000000

private def cstr (b : ByteArray) (i : Nat) : String := Id.run do
  let mut j := i
  while j < b.size && b.get! j != 0 do j := j + 1
  return String.fromUTF8! (b.extract i j)

private def isElf (b : ByteArray) : Bool := b.size ≥ 16 && u32 b 0 == 0x464c457f
private def isBitcode (b : ByteArray) : Bool := b.size ≥ 4 && (u32 b 0 == 0xdec04342 || u32 b 0 == 0x0b17c0de)

private def readObj (name : String) (b : ByteArray) : Except String Obj := do
  unless isElf b do throw s!"{name}: not an ELF object{if isBitcode b then " (LLVM bitcode)" else ""}"
  let cls := u8 b 4
  unless u8 b 5 == 1 do throw s!"{name}: a big-endian ELF object (hpl reads little-endian ones)"
  unless cls == 1 || cls == 2 do throw s!"{name}: ELF class {cls} (neither 32- nor 64-bit)"
  let w := cls == 2
  let need (n : Nat) : Except String Unit := unless n ≤ b.size do throw s!"{name}: truncated ELF object"
  need (if w then 64 else 52)
  let shoff := if w then u64 b 0x28 else u32 b 0x20
  let shentsize := if w then u16 b 0x3a else u16 b 0x2e
  let shnum0 := if w then u16 b 0x3c else u16 b 0x30
  let sec (i : Nat) : Except String (Nat × Nat × Nat × Nat × Nat) := do
    let h := shoff + i * shentsize
    need (h + shentsize)
    if w then return (u32 b (h + 4), u64 b (h + 0x18), u64 b (h + 0x20), u32 b (h + 0x28), u64 b (h + 0x38))
    else return (u32 b (h + 4), u32 b (h + 0x10), u32 b (h + 0x14), u32 b (h + 0x18), u32 b (h + 0x24))
  if shoff == 0 then return { name, defs := #[], undefs := #[] }
  let shnum ← if shnum0 == 0 then do let (_, _, s, _, _) ← sec 0; pure s else pure shnum0
  let mut defs : Array String := #[]
  let mut undefs : Array (String × Bool) := #[]
  for i in [0:shnum] do
    let (ty, off, size, link, ent) ← sec i
    unless ty == 2 do continue
    let (_, stroff, strsize, _, _) ← sec link
    need (off + size)
    need (stroff + strsize)
    let ent := if ent == 0 then (if w then 24 else 16) else ent
    for k in [1:size / ent] do
      let s := off + k * ent
      let (nm, info, shndx) := if w then (u32 b s, u8 b (s + 4), u16 b (s + 6)) else (u32 b s, u8 b (s + 12), u16 b (s + 14))
      let bind := info / 16
      unless bind == 1 || bind == 2 do continue
      unless nm < strsize do throw s!"{name}: a symbol name outside the string table"
      let n := cstr b (stroff + nm)
      if n.isEmpty then continue
      if shndx == 0 then undefs := undefs.push (n, bind == 1) else defs := defs.push n
  return { name, defs, undefs }

private def num (s : String) : Option Nat := (s.trimAscii.toString).toNat?

private def members (path : String) (b : ByteArray) : Except String (Array (String × ByteArray) × Bool) := do
  let magic := String.fromUTF8? (b.extract 0 8)
  if magic == some "!<thin>\n" then throw s!"{path}: a thin archive (hpl reads archives that hold their members)"
  unless magic == some "!<arch>\n" do return (#[(path, b)], false)
  let mut i := 8
  let mut longNames : ByteArray := .empty
  let mut objs : Array (String × ByteArray) := #[]
  while i + 60 ≤ b.size do
    let field (o n : Nat) : String := (String.fromUTF8? (b.extract (i + o) (i + o + n))).getD ""
    let raw := field 0 16
    let some size := num (field 48 10) | throw s!"{path}: a bad archive member header at {i}"
    let data := i + 60
    unless data + size ≤ b.size do throw s!"{path}: truncated archive"
    let nm := raw.trimAsciiEnd.toString
    let mut body := b.extract data (data + size)
    let mut member := ""
    if nm == "/" || nm == "/SYM64/" || nm == "__.SYMDEF" || nm == "__.SYMDEF SORTED" then member := ""
    else if nm == "//" then longNames := body
    else if nm.startsWith "#1/" then
      let some n := num (nm.drop 3).toString | throw s!"{path}: a bad BSD member name {nm}"
      member := (String.fromUTF8? (body.extract 0 n)).getD "" |>.takeWhile (· != '\x00') |>.toString
      body := body.extract n body.size
    else if nm.startsWith "/" then
      let some o := num (nm.drop 1).toString | throw s!"{path}: a bad member name {nm}"
      let mut j := o
      while j < longNames.size && longNames.get! j != 10 do j := j + 1
      let s := (String.fromUTF8? (longNames.extract o j)).getD ""
      member := ((s.dropSuffix? "/").map (·.toString)).getD s
    else member := ((nm.dropSuffix? "/").map (·.toString)).getD nm
    unless member.isEmpty do objs := objs.push (s!"{path}({member})", body)
    i := data + size + size % 2
  return (objs, true)

def read (path : String) (b : ByteArray) (ofBitcode : String → ByteArray → IO ByteArray) : ExceptT String IO (Array Obj × Bool) := do
  let (ms, ar) ← ExceptT.mk (pure (members path b))
  let mut out : Array Obj := #[]
  for (n, body) in ms do
    let body ← if isBitcode body then ofBitcode n body else pure body
    out := out.push (← ExceptT.mk (pure (readObj n body)))
  return (out, ar)

end Gear.Elf
