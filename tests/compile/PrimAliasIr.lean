import Leaner.Annot.Expect
import Hpl.Pass.Redirect
import Hpl.Pass.DeclFacts
import Hpl.Pass.Closure

open Hpl

@[expect elab]
def aliasFor (name : Lean.Name) (op : PrimOp) : ExtFn :=
  { name, kind := .standard (op.sym?.getD ""), ret := .obj, params := [] }

def checked : List PrimOp :=
  [.arr .arr .mkEmpty, .arr .arr .get!, .arr .arr .size, .arr .arr .set, .arr .arr .uset, .str .append, .str .extract]

#guard checked.all fun op =>
  let e := aliasFor `alias op
  e.standardOp? == some op && ({ e with kind := .inline (op.sym?.getD "") } : ExtFn).standardOp?.isNone

def empty (op : PrimOp) : Bool :=
  let d : Decl :=
    { name := `x, once := true, formals := [], ret := .internal
      body := .let 0 .nat false (.lit (.nat 5)) (.let 1 .internal false (.prim `new [0]) (.ret 1)) }
  DeclFacts.staticEmptyArr [aliasFor `new op] d

#guard empty (.arr .arr .mkEmpty)
#guard !empty (.arr .bytes .mkEmpty)

def dflt (op : PrimOp) : Option Nat := do
  let e := aliasFor `read op
  let ps : List ExtParam := [{ ty := .obj, borrow := false, erased := true }, { ty := .obj, borrow := true, erased := false }]
  let fl := Closure.flowWith true { decls := [], exts := [{ e with params := ps }] } {}
  fl.dflt[`read]?

#guard dflt (.arr .arr .get!) == some 1
#guard (dflt (.arr .arr .get)).isNone

def strings (kept : Bool) : List Lean.Name :=
  let ext := aliasFor `slice (.str .extract)
  let app := aliasFor `append (.str .append)
  let worker (f : Lean.Name) (n : Nat) : Decl :=
    { name := f, formals := (List.range n).map fun x => { x, tl := .internal }, ret := .internal, body := .ret 0 }
  let d : Decl :=
    { worker `caller 3 with
      body :=
        .let 3 .internal false (.prim `slice [0, 1, 2]) <|
        .let 4 .internal false (.prim `append [0, if kept then 3 else 1]) (.ret 4) }
  let p : Program := { decls := [d, worker `HplRt.String.extractRaw 3, worker `HplRt.String.append 2], exts := [ext, app] }
  (Import.rtRedirect p (fun _ _ => true)).decls.head!.body.calls.map (·.1)

#guard strings true == []
#guard strings false == [`HplRt.String.extractRaw, `HplRt.String.append]
