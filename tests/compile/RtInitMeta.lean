import Leaner.Annot.Expect

def sq (n : Nat) : Nat := n * n
@[noinline] def kind (p : Lean.ParserDescr) : Nat := match p with | .node .. => 1 | .trailingNode .. => 2 | _ => 0
@[expect run,
  noc "initialize_Init_Tactics\\(",
  noc "Lean_Parser_Tactic_case",
  noc "lean_nat_mul\\(|l_(kind|sq)(___[A-Za-z0-9_]+)?\\(" in "^main(\\._hpl)?$",
  c "^static const lean_string_object ([A-Za-z0-9_]+) = .*\\.m_data = \"49 (1(\\\\012)?)?\"\\};$" "…"
    "&\\1\\)?;$" in "^main(\\._hpl|\\._hpl_closed_[0-9a-f]+)?$",
  out "^49 1$" × 1]
def main : IO Unit := IO.println s!"{sq 7} {kind Lean.Parser.Tactic.case}"
