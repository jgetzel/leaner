module

public import Hpl.Driver.Codec.Front
public import Hpl.Driver.PassCache

public section

namespace Hpl.Pipeline

def PassCacheSpec : Prop :=
  ∀ (lib : LibTable) (s₁ s₂ : Mid.Staged) (v : Mid.Mid),
    s₁.key = s₂.key →
    Mid.mid lib s₁.front s₁.opts = .ok v →
    s₂.front.index.answers v.value.asked s₂.opts.out.dbg = s₁.front.index.answers v.value.asked s₁.opts.out.dbg →
    ∃ w, Mid.mid lib s₂.front s₂.opts = .ok w ∧ w.value.same v.value = true

end Hpl.Pipeline
