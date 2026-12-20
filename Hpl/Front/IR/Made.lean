module

public import Lean.Data.Name
import Gear.CText
open Gear

public section

namespace Hpl

inductive Made.Fusion where
  | fuse
  | builder
  | pull
  deriving Repr, Inhabited, BEq

def Made.Fusion.tag : Made.Fusion → String
  | .fuse => "_hpl_fuse_"
  | .builder => "_hpl_lb_"
  | .pull => "_hpl_pull_"

inductive Made where
  | hpl
  | lib
  | refined
  | fast
  | slow
  | unpacked
  | data
  | entry
  | uncaught
  | ffi
  | job (i : Nat)
  | clo (k : Nat)
  | flat (k : Nat)
  | other (s : String)
  | facts (uniq : List Nat)
  | tuple
  | mapLoop
  | refCell (positions : List Nat)
  | callPat (key : UInt64)
  | closed (key : UInt64)
  | drop (key : UInt64) (spine : Bool)
  | natLits
  | natLit (value : Nat)
  | ctorTag
  | trmc
  | acc
  | argProj
  | strList
  | strRun
  | walk (arity : Nat)
  | pap
  | conv
  | fusion (kind : Made.Fusion) (id : Nat)
  | size
  | shared
  | loop
  | inl
  | zip
  | forwardList
  | bounded
  | up
  | forward
  | view (index : Nat)
  deriving Repr, Inhabited, BEq

def Made.tag : Made → String
  | .hpl => "_hpl"
  | .lib => "_hpl_lib"
  | .refined => "_hpl_r"
  | .fast => "_hpl_fast"
  | .slow => "_hpl_slow"
  | .unpacked => "_hpl_u"
  | .data => "_hpl_data"
  | .entry => "_hpl_entry"
  | .uncaught => "_hpl_uncaught"
  | .ffi => "_hpl_ffi"
  | .job i => s!"_hpl_j{i}"
  | .clo k => s!"_hpl_c{k}"
  | .flat k => s!"_hpl_f{k}"
  | .other s => s
  | .facts us => "_hpl_facts" ++ String.join (us.map fun i => s!"_u{i}")
  | .tuple => "_hpl_t"
  | .mapLoop => "_hpl_m"
  | .refCell ps => "_hpl_pr" ++ "_".intercalate (ps.map toString)
  | .callPat h => s!"_hpl_cp_{h}"
  | .closed h => s!"_hpl_closed_{CText.hex16 h}"
  | .drop h sp => s!"_hpl_drop_{CText.hex16 h}{if sp then "_u" else ""}"
  | .natLits => "_hpl_natlit"
  | .natLit n => toString n
  | .ctorTag => "_hpl_tag"
  | .trmc => "_hpl_trmc"
  | .acc => "_hpl_acc"
  | .argProj => "_hpl_pa"
  | .strList => "_hpl_str"
  | .strRun => "_hpl_run"
  | .walk k => s!"_hpl_walk{k}"
  | .pap => "_hpl_pap"
  | .conv => "_hpl_conv"
  | .fusion kind i => kind.tag ++ toString i
  | .size => "_hpl_size"
  | .shared => "_hpl_shared"
  | .loop => "_hpl_loop"
  | .inl => "_hpl_inl"
  | .zip => "_hpl_zip"
  | .forwardList => "_hpl_fwdl"
  | .bounded => "_hpl_bounded"
  | .up => "_hpl_up"
  | .forward => "_hpl_fwd"
  | .view i => s!"_hpl_view{i}"

instance : Hashable Made := ⟨fun m => hash m.tag⟩

def Made.isHpl : Made → Bool
  | .natLit _ => false
  | .other s => s.startsWith "_hpl"
  | _ => true

def Made.name (m : Made) (b : Lean.Name) : Lean.Name := .str b m.tag

end Hpl
