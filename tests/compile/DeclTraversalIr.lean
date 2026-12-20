import Leaner.Annot.Expect
import Hpl.Pass.Closure

open Hpl

@[expect elab]
def fn (name : Lean.Name) : Decl :=
  { name, formals := [{ x := 0, tl := .nat }], ret := .nat, body := .ret 0 }

def input : Program :=
  { decls := [fn `left, fn `middle, fn `right], entry? := some `right, taken := [`left] }

def visit (d : Decl) : StateM (Array Lean.Name) Decl := modifyGet fun trace =>
  ({ d with name := .num d.name trace.size }, trace.push d.name)

#guard
  let (q, seen) := (input.mapDeclsM visit).run #[`start]
  seen == #[`start, `left, `middle, `right] && q.entry? == input.entry? && q.taken == input.taken &&
    q.decls.map (·.name) == [.num `left 1, .num `middle 2, .num `right 3]

#guard
  let (q, seen) := (input.flatMapDeclsM (m := StateM (Array Lean.Name)) fun d => do
    let d' ← visit d
    return if d.name == `middle then [] else [d, d']).run #[]
  seen == #[`left, `middle, `right] && q.entry? == input.entry? && q.taken == input.taken &&
    q.decls.map (·.name) == [`left, .num `left 0, `right, .num `right 2]

#guard
  let (q, log) := input.mapDeclsLogged fun d =>
    ({ d with name := .str d.name "new" }, if d.name == `middle then #[] else #[d.name, d.name])
  log == #[`left, `left, `right, `right] && q.entry? == input.entry? && q.taken == input.taken &&
    q.decls.map (·.name) == [`left.new, `middle.new, `right.new]

#guard
  let (result, seen) := (input.foldDeclsM (m := ExceptT Lean.Name (StateM (Array Lean.Name))) 0 fun n d => do
    let _ ← visit d
    if d.name == `middle then throw d.name
    return n + 1).run.run #[]
  seen == #[`left, `middle] && result matches .error `middle

def applyFn (name : Lean.Name) (args : List Operand) : Decl :=
  { name, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .internal }], ret := .internal,
    body := .let 2 (.internal) false (.ap 0 args) (.ret 2) }

#guard
  let p : Program := { decls := [applyFn `first [1], fn `idle, applyFn `second [1, 1], applyFn `last [1]],
                       exts := [flatTestExt 0] }
  let r := Closure.program p (fun _ => false) (flat := true)
  r.prog.decls.map (·.name) == p.decls.map (·.name) && !r.lateInline &&
    r.prog.exts.map (·.name) == [flatTestName 0] && r.prog.flats.map (·.idx) == [0, 1] &&
    r.log.toList matches [.site `first 2 (.kept none .unknown), .site `first 2 (.flat 0 1),
      .site `second 2 (.kept none .unknown), .site `second 2 (.flat 1 2),
      .site `last 2 (.kept none .unknown), .site `last 2 (.flat 0 1)]
