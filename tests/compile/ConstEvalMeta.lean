import Leaner.Annot.Expect
import Lean
open Lean Lean.Meta

class AltMonad (m : Type _ → Type _) extends Alternative m, Monad m

@[expect flags "--runtime" "lean", within 120 s,
  c "^/\\* hpl: AltMonad\\.toMonad \\*/$",
  herr "^\\S+:[0-9]+ consteval instAltMonadMetaM kept " under "--explain",
  obj " T initialize_tests_compile_ConstEvalMeta$" tool "nm"]
instance : AltMonad Lean.Meta.MetaM where
