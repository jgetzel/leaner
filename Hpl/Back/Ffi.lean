module

public import Gear.Elf
public import Std.Data.HashSet.Basic
import Gear.CText
open Gear

public section

namespace Hpl.Ffi
open Std

structure Need where
  sym : String
  users : Array String
  deriving Inhabited

def linked (inputs : Array (Array Elf.Obj × Bool)) (used : HashSet String) : Array Elf.Obj := Id.run do
  let mut inc : Array Bool := #[]
  let mut flat : Array Elf.Obj := #[]
  for (os, ar) in inputs do
    for o in os do flat := flat.push o; inc := inc.push !ar
  let mut defined : HashSet String := {}
  let mut strong : HashSet String := {}
  for i in [0:flat.size] do
    if inc[i]! then
      for d in flat[i]!.defs do defined := defined.insert d
      for (u, s) in flat[i]!.undefs do if s then strong := strong.insert u
  let mut changed := true
  while changed do
    changed := false
    for i in [0:flat.size] do
      if inc[i]! then continue
      let o := flat[i]!
      if o.defs.any fun d => !defined.contains d && (used.contains d || strong.contains d) then
        inc := inc.set! i true
        changed := true
        for d in o.defs do defined := defined.insert d
        for (u, s) in o.undefs do if s then strong := strong.insert u
  return (flat.zip inc).filterMap fun (o, b) => if b then some o else none

def needs (objs : Array Elf.Obj) (provided : String → Bool) : Array Need := Id.run do
  let defined : HashSet String := objs.foldl (fun s o => o.defs.foldl (·.insert ·) s) {}
  let mut users : HashMap String (Array String) := {}
  let mut order : Array String := #[]
  for o in objs do
    for (u, _) in o.undefs do
      unless CText.isLeanSym u && !defined.contains u && !provided u do continue
      match users[u]? with
      | some us => unless us.contains o.name do users := users.insert u (us.push o.name)
      | none => users := users.insert u #[o.name]; order := order.push u
  return order.map fun s => { sym := s, users := users.getD s #[] }

end Hpl.Ffi
