module

import Leaner.Annot.Expect
meta import Hpl.Back.EmitC.Chunks
open Gear

meta section

open Lean Hpl Hpl.EmitC

@[expect elab]
def body (sym : String) (calls : List String := []) : C.Item :=
  .fn { sym, link := { scope := .hidden }, ret := .void, params := [], locals := [],
        body := calls.map (fun s => .call none (.fn s) []) ++ [.retVoid] }

def unit : C.CUnit := {
  decls := #[
    { name := `left, items := [body "first" ["target"]], join := [body "joinFn"] },
    { name := `right, items := [body "second" ["bridge"]] },
    { name := `worker, items := [body "target"] },
    { name := `other, items := [body "helper"] }]
  glue := [(some `other, [.item (body "bridge" ["helper"])])] }

def functions := (chunkFns unit).map fun (n, b) => (n, n == `worker, b)

def plan (budget : Nat) : Chunk.Plan :=
  (Chunk.plan 2 budget unit functions).toOption.get!

def packed := plan (functions.foldl (fun a f => a + (tops f.2.2).utf8ByteSize) 0)

#guard packed.placement.size == 5
#guard packed.placement[0]! == packed.placement[1]!
#guard packed.placement[0]! == packed.placement[3]!
#guard packed.placement[2]! == packed.placement[4]!
#guard packed.placement[0]! != packed.placement[2]!
#guard (plan 0).placement == functions.map (Chunk.part 2 ·.1)
#guard (plan 1).placement[0]! == (plan 1).placement[1]!
#guard (Chunk.plan 4 1 unit functions).toOption.get!.placement.toList.eraseDups.length == 4
#guard packed.names.size == 1
#guard packed.names[0]!.2.2 == packed.placement[3]!
#guard (Codec.decode (Codec.encode packed) : Option Chunk.Plan).any fun p =>
  p.placement == packed.placement && p.names == packed.names

def texts := (Chunk.print packed unit).map tops

#guard texts[packed.placement[0]!]!.contains (packed.names[0]!.2.1 ++ "_impl(")
#guard !texts[packed.placement[2]!]!.contains (packed.names[0]!.2.1 ++ "_impl(")
