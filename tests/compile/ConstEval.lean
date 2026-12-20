import Leaner.Annot.Expect
def buildTable (n : Nat) : Array Nat := Id.run do
  let mut a := #[]
  for i in [0:n] do
    a := a.push (i * i % 1009)
  return a

def table : Array Nat := buildTable 1000

def solid (c r : Nat) : Bool := (r >= 16 && c % 20 < 17) || (r == 11 && c % 16 < 5)
def tiles : ByteArray := ByteArray.mk ((Array.range (40 * 24)).map fun i => if solid (i % 40) (i / 40) then 1 else 0)

structure Body where
  x : Float
  v : Float
  m : Float
  deriving Inhabited

def pi : Float := 3.141592653589793
def mass : Float := 4 * pi * pi
def bodies : Array Body :=
  #[⟨0, 0, mass⟩, ⟨4.84143144246472090e+00, 1.66007664274403694e-03 * 365.24, 9.54791938424326609e-04 * mass⟩,
    ⟨-1.0e-310, -0.0, 1.0 / 0.0⟩]

def names : List (String × UInt32) := (List.range 5).map fun i => (s!"n{i}·é", i.toUInt32 * 7)
def small : UInt64 := 3 ^ 39
def floats : FloatArray := ⟨#[1.5, 2.25, pi]⟩

def bad : Nat := #[1, 2, 3][7]!
unsafe def lateImpl : Nat := let t := unsafeBaseIO IO.monoMsNow; t / (t + 1)
@[implemented_by lateImpl] def late : Nat := 0
def slow : Nat := Id.run do
  let mut s := 0
  for i in [0:3000000] do
    s := s + i
  return s
def linear : Nat := let bs := (ByteArray.mk #[0,1,2]).markLinear; let cs := bs.push 9; cs.size + bs.size
def huge : Array Nat := Array.replicate 140000 7
def fns : List (Nat → Nat) := (List.range 2).map fun i => (· + i)
def big : Nat := 2 ^ 70
def bigInt : Int := -(2 ^ 80) - 7
def extFns : List (List Nat → Nat) := (List.range 2).map fun _ => List.length

@[noinline] def use (i : Nat) : Nat := table[i % 1000]! + tiles[i % 960]!.toNat + (bodies[i % 3]!).m.toUInt64.toNat

@[expect run, flags "--runtime" "lean",
  exec,
  exec env "LEAN_ABORT_ON_PANIC=1" exit 134,
  exec env "LEAN_ABORT_ON_NONLINEAR=1" exit 1 stderr "markLinear",
  herr "^\\S+:[0-9]+ consteval table baked " under "--explain",
  c "^LEAN_EXPORT [a-z0-9_]*\\*? l_table = ",
  noc "^l_table = l_table___init\\(\\);$",
  herr "^\\S+:[0-9]+ consteval tiles baked " under "--explain",
  c "^LEAN_EXPORT [a-z0-9_]*\\*? l_tiles = ",
  noc "^l_tiles = l_tiles___init\\(\\);$",
  herr "^\\S+:[0-9]+ consteval bodies baked " under "--explain",
  c "^LEAN_EXPORT [a-z0-9_]*\\*? l_bodies = ",
  noc "^l_bodies = l_bodies___init\\(\\);$",
  herr "^\\S+:[0-9]+ consteval names baked " under "--explain",
  c "^LEAN_EXPORT [a-z0-9_]*\\*? l_names = ",
  noc "^l_names = l_names___init\\(\\);$",
  herr "^\\S+:[0-9]+ consteval pi baked " under "--explain",
  c "^LEAN_EXPORT [a-z0-9_]*\\*? l_pi = ",
  noc "^l_pi = l_pi___init\\(\\);$",
  herr "^\\S+:[0-9]+ consteval mass baked " under "--explain",
  c "^LEAN_EXPORT [a-z0-9_]*\\*? l_mass = ",
  noc "^l_mass = l_mass___init\\(\\);$",
  herr "^\\S+:[0-9]+ consteval small baked " under "--explain",
  c "^LEAN_EXPORT [a-z0-9_]*\\*? l_small = ",
  noc "^l_small = l_small___init\\(\\);$",
  herr "^\\S+:[0-9]+ consteval floats baked " under "--explain",
  c "^LEAN_EXPORT [a-z0-9_]*\\*? l_floats = ",
  noc "^l_floats = l_floats___init\\(\\);$",
  herr "^\\S+:[0-9]+ consteval fns baked " under "--explain",
  c "^LEAN_EXPORT [a-z0-9_]*\\*? l_fns = ",
  noc "^l_fns = l_fns___init\\(\\);$",
  herr "^\\S+:[0-9]+ consteval big baked " under "--explain",
  c "^LEAN_EXPORT [a-z0-9_]*\\*? l_big = ",
  noc "^l_big = l_big___init\\(\\);$",
  herr "^\\S+:[0-9]+ consteval bigInt baked " under "--explain",
  c "^LEAN_EXPORT [a-z0-9_]*\\*? l_bigInt = ",
  noc "^l_bigInt = l_bigInt___init\\(\\);$",
  herr "^\\S+:[0-9]+ consteval bad kept .*panics" under "--explain",
  c "^l_bad = l_bad___init\\(\\);$",
  herr "^\\S+:[0-9]+ consteval lateImpl kept .*refused: " under "--explain",
  c "^l_lateImpl = l_lateImpl___init\\(\\);$",
  herr "^\\S+:[0-9]+ consteval slow kept .*out of fuel" under "--explain",
  c "^l_slow = l_slow___init\\(\\);$",
  herr "^\\S+:[0-9]+ consteval huge kept .*more than 1048576 bytes" under "--explain",
  c "^l_huge = l_huge___init\\(\\);$",
  herr "^\\S+:[0-9]+ consteval extFns kept .*a closure of .*, a function of another module" under "--explain",
  c "^l_extFns = l_extFns___init\\(\\);$",
  herr "^\\S+:[0-9]+ consteval linear kept .*refused: denied: calls" under "--explain",
  c "^l_linear = l_linear___init\\(\\);$",
  c "^l_table = l_table___init\\(\\);$" under "-Z disable=consteval",
  noc "hpl_g_" under "-Z disable=consteval"]
def main : IO Unit := do
  IO.println s!"{(List.range 50).foldl (fun s i => s + use (i * 37)) 0}"
  IO.println s!"{table.size} {table[999]!} {tiles.size} {tiles.toList.foldl (· + ·.toNat) 0}"
  for b in bodies do IO.println s!"{b.x} {b.v} {b.m} {b.x.toBits} {b.v.toBits}"
  IO.println s!"{names} {small} {floats} {pi} {mass}"
  IO.println s!"{bad} {late} {slow} {huge.size} {fns.map (· 3)} {big} {bigInt} {extFns.map (· [4, 5])} {linear}"
