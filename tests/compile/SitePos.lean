import Leaner.Annot.Expect
def step (s : Array Nat) (c : Nat) : Array Nat :=
  if c == 7 then s.push 1 else s.push c

def walk : List Nat → Array Nat → Array Nat
  | [], acc => acc
  | c :: cs, acc => walk cs (step acc c)

@[expect run,
  hout "^tests/compile/SitePos\\.lean:3:31 site step#[0-9]+ uniq - Array\\.push c=lean_array_push var=x0 name=s origin=param origin-fn=step$" under "--report" × 1,
  hout "^tests/compile/SitePos\\.lean:3:17 site step#[0-9]+ uniq - Array\\.push c=lean_array_push var=x0 name=s origin=param origin-fn=step$" under "--report" × 1,
  hout "^tests/compile/SitePos\\.lean:3:31 site walk[^ ]* uniq .*Array\\.push .* origin-fn=step$" under "--report",
  hout "^tests/compile/SitePos\\.lean:3:17 site walk[^ ]* uniq .*Array\\.push .* origin-fn=step$" under "--report",
  hout " site walk[^ ]* uniq .*Array\\.push" under "--report" except "^tests/compile/SitePos\\.lean:3:(17|31) .* origin-fn=step$" × 0,
  hout "^" under "--report --json" json,
  hout "\"fn\":\"walk[^\"]*\",.*\"origin_fn\":\"step\",.*\"pos_kind\":\"expr\",\"record\":\"site\"" under "--report --json",
  hout "\"pos_kind\":\"expr\",\"record\":\"site\"" under "--report --json" except "\"origin_fn\":" × 0,
  hout "\"origin_fn\":.*\"record\":\"site\"" under "--report --json" except "\"pos_kind\":\"expr\"" × 0,
  prof "\"fn\":\"walk[^\"]*\",\"kind\":\"uniq\",\"pos\":\"tests/compile/SitePos\\.lean:3:31\","]
def main (args : List String) : IO Unit :=
  let a := #[args.length]
  IO.println ((walk [3, 7, args.length] a).size + a.size)
