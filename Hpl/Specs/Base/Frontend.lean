module

public import Hpl.Base.Frontend

public section

namespace Hpl.Io

def FrontendSpec : Prop :=
  (∀ st, pickModName (some st) = some st.name) ∧ pickModName none = none

end Hpl.Io
