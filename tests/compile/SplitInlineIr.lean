import Leaner.Annot.Expect
import Hpl.Back.EmitC.Chunks

open Hpl Hpl.EmitC

@[expect elab]
def helper : Decl :=
  { name := `helper, formals := [], ret := .u64, body := .unreachable, internal := true, cinline := true }

def emitted (name : Lean.Name) (body : List C.Stmt) (link : C.Link := { scope := .hidden }) : C.DeclOut :=
  { name, protos := [.proto link .u64 name.toString []],
    items := [.fn { link, sym := name.toString, ret := .u64, params := [], locals := [], body }] }

def localFn (n : Nat) : C.DeclOut := emitted `helper [.ret (.lit (.dec n))]

def caller := emitted `caller [.retCall false (.fn "helper") []]

def placed (d := helper) (o := localFn 1) (extra := caller)
    (glue : List (Option Lean.Name × List C.Top) := []) : C.CUnit :=
  splitInline { decls := [d] } { decls := #[o, extra], glue }

def active (u : C.CUnit) : Bool := (u.decls[0]!.fns.head!).link.inl == .always

def wrapper (scope : C.Scope) (args : List C.Expr := []) (key : Option Lean.Name := none) : List (Option Lean.Name × List C.Top) :=
  [(key, (emitted `wrapper [.ret (.cast .u64 (.call (.var "helper") args))] { scope }).items.map .item)]

#guard active (placed (glue := wrapper .static))
#guard !active (placed (glue := wrapper .plain))
#guard active (placed (glue := wrapper .plain (key := some `caller)))
#guard !active (placed (glue := wrapper .static [.addr (.var "helper")]))
#guard !active (placed (glue := [(some `helper, [])]))
#guard !active (placed (glue := [(none, [.legacy "void *ptr = &helper;" ["ptr"] ["helper"]])]))
#guard !active (placed (extra := { caller with objEntry := true }))
#guard !active (placed (extra := emitted `addr [.ret (.var "helper")]))
#guard !active (placed (extra := { caller with items := [.global { scope := .static } .obj "fp" (some (.addr (.var "helper")))] ++ caller.items }))
#guard !active (placed (o := { localFn 1 with items := [.global { scope := .static } .obj "state" none] ++ (localFn 1).items }))
#guard !active (placed (o := emitted `helper [] { scope := .leanExport }))
#guard !active (placed { helper with once := true })
#guard !active (placed { helper with baked := some { root := .box 0 } })
#guard !active (placed { helper with made := [(`f, .lib)] })
#guard !active (placed { helper with cinline := false })

def copies (n k : Nat) : Option (String × Array String) := do
  let u := placed (o := localFn n)
  let fs := (chunkFns u).map fun (s, b) => (s, s == `caller, b)
  let .ok p := Chunk.plan k 0 u fs | none
  let [(_, name, _)] := p.names.toList | none
  return (name, (Chunk.print p u).map tops)

#guard [1, 3].all fun k => Id.run do
  let some (name, texts) := copies 1 k | return false
  let some (other, _) := copies 2 k | return false
  let owner := tops (placed (o := localFn 1)).decls[0]!.parts[0]!
  return name != other && texts.size == k && (texts.filter (·.contains owner)).size == 1 &&
    texts.all (fun t => (t.splitOn "always_inline)) uint64_t helper(void) {").length == 2)
