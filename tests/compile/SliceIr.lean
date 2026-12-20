import Leaner.Annot.Expect
import Hpl.Pass.Fuse.Str
import Hpl.Driver.Explain
import Hpl.Spec.Fuse
import Hpl.Sem.Interp
open Hpl Lean

@[expect elab]
def loop (name : Lean.Name) (extra finI : Bool) : Decl :=
  let step : Code :=
    .let 5 (.internal) false (.lit .erased) <| .let 6 (.internal) false (.prim `Array.uget [5, 0, 1, 5]) <|
    .let 7 (.internal) false (.prim `Nat.add [3, 6]) <|
    (if extra then fun k => .let 11 (.internal) false (.prim `USize.toNat [1]) <| .let 12 (.internal) false (.prim `Nat.add [7, 11]) k else id) <|
    .let 8 (.usize) false (.lit (.int .usize 1)) <| .let 9 (.usize) false (.prim `USize.add [1, 8]) <|
    .let 10 (.internal) false (.call name [0, 9, 2, if extra then 12 else 7]) (.ret 10)
  let fin : Code := if finI then .let 13 (.internal) false (.prim `USize.toNat [1]) (.ret 13) else .ret 3
  { name, formals := [{ x := 0, tl := (.internal) }, { x := 1, tl := (.usize) }, { x := 2, tl := (.usize) }, { x := 3, tl := (.internal) }], ret := (.internal),
    body := .let 4 (.u8) false (.prim `USize.decEq [1, 2]) <| .cases 4 [(0, step), (1, fin)] none }

def caller (c : Lean.Name) : Decl :=
  { name := `f, formals := [{ x := 0, tl := (.internal) }, { x := 1, tl := (.internal) }, { x := 2, tl := (.internal) }], ret := (.internal),
    body := .let 3 (.internal) false (.prim `Array.extract._redArg [0, 1, 2]) <| .let 4 (.internal) false (.lit .erased) <|
      .let 5 (.internal) false (.prim `Array.size [4, 3]) <| .let 6 (.usize) false (.prim `USize.ofNat [5]) <|
      .let 7 (.usize) false (.lit (.int .usize 0)) <| .let 8 (.internal) false (.lit (.nat 0)) <| .let 9 (.internal) false (.call c [3, 7, 6, 8]) (.ret 9) }

def tp : Std.HashSet Lean.Name := Fuse.totalPrims [] fun _ => true

def decls : Std.HashMap Lean.Name Decl :=
  [loop `C false false, loop `Ci true false, loop `Cf false true].foldl (fun m d => m.insert d.name d) {}

def sliced (c : Lean.Name) : Decl × Bool × Array String :=
  let (d, hit, es) := Fuse.sliceDecl tp decls (caller c)
  (d, hit, es.map Explain.fuseLine)

#guard (sliced `C).2.1 && (sliced `C).2.2 == #["fuse\tf\tx_3\tArray.extract._redArg\tC\tsliced\tx_0"]
#guard !(sliced `Ci).2.1 && (sliced `Ci).2.2 == #["fuse\tf\tx_3\tArray.extract._redArg\t-\tkept\tthe consumer reads its counter otherwise than as the array's index"]
#guard !(sliced `Cf).2.1 && (sliced `Cf).2.2 == #["fuse\tf\tx_3\tArray.extract._redArg\t-\tkept\tthe consumer reads its counter otherwise than as the array's index"]
#guard !(reprStr (sliced `C).1.body).contains "extract" && (reprStr (sliced `C).1.body).contains "Hpl.Expr.call `C [0, 17, 18, 8]"

def rowMap (extra : Code → Code := id) : Decl :=
  let step : Code :=
    .let 4 ((.stated (.const ``Float) .f64)) false (.prim `FloatArray.get! [0, 1]) <|
    .let 5 .internal false (.prim `FloatArray.set! [0, 1, 4]) <|
    .let 6 .nat false (.lit (.nat 1)) <|
    .let 7 .nat false (.prim `Nat.add [1, 6]) <| extra <|
    .let 8 .internal false (.call `rowMap [5, 7, 2]) (.ret 8)
  { name := `rowMap, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .nat }, { x := 2, tl := .nat }], ret := .internal
    body := .let 3 .cmp false (.prim `Nat.decLt [1, 2]) <| .cases 3 [(0, .ret 0), (1, step)] none }

def rowView (m : Decl) (start := 0) : Bool :=
  let d : Decl :=
    { name := `view, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .nat }, { x := 2, tl := .nat }], ret := .internal
      body := .let 3 .internal false (.prim `LeanerPar.getRow [0, 1, 2]) <|
        .let 4 .nat false (.lit (.nat start)) <|
        .let 5 .nat false (.prim `FloatArray.size [3]) <|
        .let 6 .internal false (.call `rowMap [3, 4, 5]) <|
        .let 7 .internal false (.prim `LeanerPar.setRow [0, 1, 2, 6]) (.ret 7) }
  (Fuse.sliceDecl tp (decls.insert m.name m) d).2.1

#guard rowView (rowMap id)
#guard !rowView (rowMap id) 1
#guard !rowView (rowMap fun k => .let 9 .nat false (.prim `Nat.add [1, 2]) k)
#guard !rowView (rowMap fun k => .let 9 .nat false (.prim `FloatArray.size [5]) k)
#guard !rowView (rowMap fun k => .let 9 .internal false (.call `escape [5]) k)
#guard !rowView (rowMap fun k => .let 9 ((.stated (.const ``Float) .f64)) false (.prim `FloatArray.get! [0, 1]) k)
#guard !rowView (rowMap fun _ => .ret 5)
