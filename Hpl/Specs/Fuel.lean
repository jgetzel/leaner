module

public import Hpl.Sem.Interp
public import Hpl.Specs.Heap
public meta import Hpl.Specs.Rules
public import Hpl.Specs.Defs.Refines
public import Hpl.Specs.WP

public section

namespace Hpl.Interp

syntax (name := rules_le_base) "le_base" : tactic
syntax (name := rules_le_step) "le_step" : tactic
syntax (name := rules_le_auto) "le_auto" : tactic
macro_rules (kind := rules_le_base) | `(tactic| le_base) => `(tactic| run_rules le_base)
macro_rules (kind := rules_le_step) | `(tactic| le_step) => `(tactic| run_rules le_step)
macro_rules (kind := rules_le_auto) | `(tactic| le_auto) => `(tactic| run_rules le_auto)

namespace Le

end Le

end Hpl.Interp
