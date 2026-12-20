import tests.compile.AdoptLib
import tests.compile.AdoptLibB
import Leaner.Annot.Expect

def wholeS (a : Array S) : UInt64 := go 0 0 where
  go (i : Nat) (acc : UInt64) : UInt64 :=
    if h : i < a.size then go (i + 1) (acc * 17 + a[i].x + a[i].y * a[i].z) else acc

def mkQ (n : Nat) : Array (UInt64 × UInt64) := go n #[] where
  go (i : Nat) (a : Array (UInt64 × UInt64)) : Array (UInt64 × UInt64) :=
    match i with
    | 0 => a
    | i + 1 => go i (a.push (i.toUInt64 * 5, i.toUInt64 + 2))

def wholeQ (a : Array (UInt64 × UInt64)) : UInt64 := go 0 0 where
  go (i : Nat) (acc : UInt64) : UInt64 :=
    if h : i < a.size then go (i + 1) (acc * 3 + (a[i].1 ^^^ a[i].2)) else acc

def localP (a : Array (Nat × Nat)) : Nat := go 0 0 where
  go (i : Nat) (acc : Nat) : Nat :=
    if h : i < a.size then go (i + 1) (acc + a[i].2 - a[i].1) else acc

@[expect run, flags "--runtime" "lean" "-Z" "disable=clone" "--hpli" "{dir}/hpli",
  c "^static inline lean_object\\* hpl_a[0-9]+_push_u\\(.*\\) \\{$" "…" "^lean_to_array\\(a\\)->m_size = s \\+ 2;$" lib "AdoptLib",
  c "hpl_a[0-9]+_push_u\\(" in "^AdoptLib\\.mkP\\.go\\._hpl_fast$" lib "AdoptLib",
  c "^soa\tArray \\(S\\)\tplanes\t" lib "AdoptLib.notes",
  c "^soa\tArray \\(Prod UInt64 UInt64\\)\tplanes\t" lib "AdoptLib.notes",
  c "^soa\tArray \\(Prod UInt64 UInt64\\)\tkept\t" lib "AdoptLibB.notes",
  herr "^soa\tArray \\(S\\)\tkept\t" under "! --runtime lean --explain -Z disable=clone -Z disable=stride",
  herr "^soa\tArray \\(Prod UInt64 UInt64\\)\tkept\t" under "! --runtime lean --explain -Z disable=clone -Z disable=stride",
  herr "^soa\tArray \\(S\\)\tplanes\tadopted$" under "--explain",
  herr "^soa\tArray \\(Prod UInt64 UInt64\\)\tplanes\tadopted$" under "--explain",
  herr "^abi\\.mismatch" under "--explain" × 2,
  herr "^abi\\.mismatch\tmain\tAdoptLibB\\.dotQ\ta\t" under "--explain" × 1,
  herr "^abi\\.mismatch\tmain\tAdoptLibB\\.dotQ\\._hpl_r\ta\t" under "--explain" × 1,
  herr "^abi\\.mismatch.*\"planar\":true.*\"planar\":false" under "--explain",
  c "= \\1\\(" bind "AdoptLib.hpli" "\"fn\":\"AdoptLib\\.mkS\",\"kind\":\"worker\".*\"sym\":\"([^\"]*)\"",
  c "= \\1\\(" bind "AdoptLib.hpli" "\"fn\":\"AdoptLib\\.sumX\",\"kind\":\"worker\".*\"sym\":\"([^\"]*)\"",
  c "= \\1\\(" bind "AdoptLib.hpli" "\"fn\":\"AdoptLib\\.mkP\",\"kind\":\"worker\".*\"sym\":\"([^\"]*)\"",
  c "= \\1\\(" bind "AdoptLib.hpli" "\"fn\":\"AdoptLib\\.sumP\",\"kind\":\"worker\".*\"sym\":\"([^\"]*)\"",
  c "= \\1\\(" bind "AdoptLib.hpli" "\"fn\":\"AdoptLib\\.sumQ\",\"kind\":\"worker\".*\"sym\":\"([^\"]*)\"",
  noc "hpl_l_AdoptLibB",
  c "= l_AdoptLibB_dotQ\\(" × 1,
  variant "-Z disable=stride",
  herr "^abi\\.mismatch" under "--explain -Z disable=stride" × 4,
  herr "^abi\\.mismatch\tmain\tAdoptLib\\.mkP\tresult\tobject\t.*\"stride\":2" under "--explain -Z disable=stride" × 1,
  herr "^abi\\.mismatch\tmain\tAdoptLib\\.sumP\ta\tobject\t.*\"stride\":2" under "--explain -Z disable=stride" × 1,
  herr "^abi\\.mismatch\tmain\tAdoptLibB\\.dotQ(\\._hpl_r)?\ta\t.*\"planar\":true.*\"planar\":false" under "--explain -Z disable=stride" × 2,
  c "= l_AdoptLib_mkP\\(" under "-Z disable=stride" × 1,
  c "= l_AdoptLib_sumP\\(" under "-Z disable=stride" × 1,
  c "= l_AdoptLibB_dotQ\\(" under "-Z disable=stride" × 1,
  noc "hpl_l_AdoptLib(B|_(mkP|sumP))" under "-Z disable=stride",
  c "= \\1\\(" bind "AdoptLib.hpli" "\"fn\":\"AdoptLib\\.mkS\",\"kind\":\"worker\".*\"sym\":\"([^\"]*)\"" under "-Z disable=stride",
  c "= \\1\\(" bind "AdoptLib.hpli" "\"fn\":\"AdoptLib\\.sumX\",\"kind\":\"worker\".*\"sym\":\"([^\"]*)\"" under "-Z disable=stride",
  c "= \\1\\(" bind "AdoptLib.hpli" "\"fn\":\"AdoptLib\\.sumQ\",\"kind\":\"worker\".*\"sym\":\"([^\"]*)\"" under "-Z disable=stride"]
def main : IO Unit := do
  let s := AdoptLib.mkS 1000
  IO.println (AdoptLib.sumX s)
  IO.println (wholeS s)
  let p := (AdoptLib.mkP 1000).push (7, 1 <<< 70)
  IO.println (AdoptLib.sumP p)
  IO.println (localP p)
  let q := mkQ 1000
  IO.println (AdoptLib.sumQ q)
  IO.println (AdoptLibB.dotQ q)
  IO.println (wholeQ q)
