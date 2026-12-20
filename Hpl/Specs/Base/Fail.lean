module

public import Hpl.Base.Fail

public section

namespace Hpl

def FailSpec : Prop :=
  (∀ f : Fail, Fail.ofTag? f.tag = some f) ∧
  (∀ f : Fail, Fail.ofMessage? f.message = some f) ∧
  (∀ s f, Fail.ofText? s = some f → f.text = s)

end Hpl
