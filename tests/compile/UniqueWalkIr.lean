import Leaner.Annot.Expect
import Hpl.Pass.Unique
import Hpl.Pass.UniqueDeep

open Hpl Hpl.Unique

@[expect elab] def nested : Code :=
  .jp 7 [] {}
    (.cases 0 [(0, .unreachable), (1, .inc 1 1 (.jp 7 [] {} (.ret 0) (.jmp 7 [])))]
      (some (.dec 0 (.jmp 7 []))))
    (.jp 7 [] {} (.inc 1 1 (.ret 1)) (.jmp 7 []))

def spans := Walk.scan (fun n _ => n + 1) 0 10 nested
#guard spans.1 == nested.fold (fun n _ => n + 1) 0
#guard spans.2.ends[11]? == some #[12, 15]
#guard spans.2.joins[10]? == some (16, true)
#guard spans.2.joins[12]? == some (14, false)
#guard spans.2.joins[16]? == some (18, false)

def loop : Code :=
  .jp 8 [] {}
    (.cases 0 [(1, .let 4 (.internal) false (.lit .erased) (.jmp 8 []))] (some (.ret 2)))
    (.ret 3)

def lives :=
  let rc : RC.Ctx := { objs := {0, 1, 2, 3, 4}, unowned := {}, masks := {}, consts := {} }
  (liveMap rc {} 1 loop).run {}

#guard lives.1.2 == 7
#guard lives.1.1.toList == [3]
#guard (lives.2.getD 1 {}).toList.mergeSort == [0, 2]
#guard (lives.2.getD 3 {}).toList.mergeSort == [0, 2]

def branches : Code :=
  .cases 0 [(0, .unreachable), (1, .jp 9 [] {} (.ret 1) (.jmp 9 []))]
    (some (.let 2 (.internal) false (.lit (.str "test")) (.ret 2)))

def checkNodes : Bool :=
  let d : Decl := { name := `f, formals := [{ x := 0, tl := .u8 }, { x := 1, tl := .internal }], ret := .internal,
                    body := branches, rmode := { unique := true } }
  let p : Program := { decls := [d] }
  let ctx : Ctx := { toBase := Base.ofDecl p d {} {}, userBorrow := [], retains := {} }
  let a := ((go 1 branches).exec ctx {}).2
  let b := (((Walk.analysis (plainHooks {})).run 1 branches).exec ctx {}).2
  a.facts.map (·.node) == #[5] && a.facts.map (·.node) == b.facts.map (·.node) &&
    a.diags.map (fun d => (d.node, d.msg)) == b.diags.map (fun d => (d.node, d.msg))

#guard checkNodes

def deepNodes : Bool :=
  let d : Decl := { name := `f, formals := [{ x := 0, tl := .u8 }, { x := 1, tl := .internal }], ret := .internal, body := branches }
  let p : Program := { decls := [d] }
  let s := Deep.walkDecl {} p (Ctx.index p) {} (fun _ => false) {} {} {} {} d
  s.rets.size == 2 && (s.rets[1]?.bind Deep.DSt.origin).any (·.node == 5)

#guard deepNodes
