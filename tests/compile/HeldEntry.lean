import tests.compile.HeldEntryLib
import Leaner.Annot.Expect

def fix (d0 : D) : D :=
  let d := dropSome d0
  { d with utys := d.utys ++ d0.utys.filter (·.1 % 3 == 0) }

def run (ds : List D) : List D × List D := Id.run do
  let mut memo : Array (D × D) := #[]
  for d0 in ds do
    memo := memo.push (d0, fix d0)
  return (memo.toList.map (·.1), memo.toList.map (·.2))

@[expect run, flags "--hpli" "{dir}/hpli", libflags "-Z" "no-unbox",
  c "^(x_[0-9]+) = lean_ctor_get\\((x_[0-9]+), 1\\);$" "…"
    "^if \\(LEAN_LIKELY\\(lean_is_exclusive\\(\\2\\)\\)\\) \\{$"
    "^(x_[0-9]+) = \\2;$" "^\\} else \\{$" "…" "^lean_inc\\(\\1\\);$" "…"
    "^\\3 = HPL_RESET_COPY\\(\\2, " "…"
    "^(x_[0-9]+) = l_List_filterTR_loop___at___00dropSome_spec__[0-9]+___hpl__lb__[0-9]+___hpl__entry\\(\\1, " "…"
    "^(x_[0-9]+) = \\3;$" "^lean_ctor_set\\(\\5, 1, \\4\\);$" in "^dropSome$" lib "HeldEntryLib",
  c "^(x_[0-9]+) = lean_is_exclusive\\((x_[0-9]+)\\);$" "^switch \\(\\1\\) \\{$" "^case 1: \\{$"
    "^HPL_MUSTTAIL return (l_List_filterTR_loop___at___00dropSome_spec__[0-9]+___hpl__lb__[0-9]+)___hpl__fast\\(\\2, "
    "^\\}$" "^default: \\{$" " = \\3___hpl__shared___hpl__fast\\(\\2, "
    in "^List\\.filterTR\\.loop\\._at_\\.dropSome\\.spec_[0-9]+\\._hpl_lb_[0-9]+\\._hpl_entry$" lib "HeldEntryLib"]
def main (args : List String) : IO UInt32 := do
  let n := 6 + args.length
  let ds := (List.range n).map fun i => ({ name := s!"d{i}", utys := (List.range (i + 2)).map (fun j => (j, s!"t{i}_{j}")), uret := some s!"r{i}xx", extra := #[(i.toUInt64, 7)] } : D)
  let (a, b) := run ds
  let junk := (List.range 50).map fun j => (List.range j).map fun k => (k, s!"junk{k}")
  IO.println s!"{junk.length} {a.map (·.utys)} {b.map (·.utys)} {a.map (·.uret)} {b.map (·.uret)} {a.map (·.extra)} {b.map (·.extra)}"
  return 0
