module

public import Hpl.Spec.PassCache
public import Gear.Codec
public import Hpl.Base.Options
import Gear.Codec.Derive
import Hpl.Front.Codec
import Hpl.Front.Import.RtStore

public section

namespace Hpl.Codec
open Gear.Codec
open Hpl

instance : Codec Target.Target where
  put t := Codec.put t.name
  get n := do
    let some t := Gear.Spell.find? (← Codec.get n) | Dec.fail
    return t

derive_codec PassCache.Facts Driver.Pre Knob Exp OptLevel Flags Options.ToolchainLayout Options.LayoutPolicy Options.UniqueMutant Options.PermMutant

end Hpl.Codec
