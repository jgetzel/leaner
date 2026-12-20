import sys


def fns(n):
    out = ["structure St where", "  a : Nat", "  b : Array Nat", "  c : String", "  d : Option Nat", ""]
    for i in range(n):
        out += [
            f"def f{i} (s : St) (x : Nat) : St :=",
            f"  if x % {i + 2} == 0 then {{ s with a := s.a + x * {i + 1}, b := s.b.push (x + {i}) }}",
            "  else match s.d with",
            f'    | some v => {{ s with d := some (v + {i}), c := s.c ++ "{i}" }}',
            "    | none => { s with d := some x }",
            "",
        ]
    out += ["def run (s : St) (x : Nat) : St :=", "  let s := s"]
    out += [f"  let s := f{i} s (x + {i})" for i in range(n)]
    out += [
        "  s",
        "",
        "def main : IO Unit := do",
        '  let s := run { a := 0, b := #[], c := "", d := none } 7',
        '  IO.println s!"{s.a} {s.b.size} {s.c.length}"',
    ]
    return out


def depth(n):
    out = ["def g0 (x : Nat) (acc : Array Nat) : Array Nat := acc.push x"]
    for i in range(1, n):
        out += [
            f"def g{i} (x : Nat) (acc : Array Nat) : Array Nat :=",
            f"  if x % 3 == {i % 3} then g{i - 1} (x + 1) (acc.push {i}) else g{i - 1} (x * 2) acc",
        ]
    out += ["", f"def main : IO Unit := IO.println (g{n - 1} 1 #[]).size"]
    return out


kinds = {"fns": fns, "depth": depth}
print("\n".join(kinds[sys.argv[1]](int(sys.argv[2]))))
