module

public import Hpl.Front.Import.RtStore
import all Hpl.Front.Import.RtStore

open Gear

public section

namespace Hpl.Goals
open Hpl

def RtStoreSpec : Prop :=
  (∀ k b e, Import.RtStore.read k b = some e → Cache.hit? k b = some (Codec.encode e)) ∧
  ∀ k e e', k.size < 2^64 → Import.RtStore.canon e = some e' → Import.RtStore.read k (Cache.entry k (Codec.encode e')) = some e'

end Hpl.Goals
