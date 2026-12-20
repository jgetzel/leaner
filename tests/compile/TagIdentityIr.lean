import Leaner.Annot.Expect
import Hpl.Back.EmitC.Program
import Hpl.Pass.DeclFacts

open Hpl

@[expect elab] def items (d : Decl) (e : EmitC.EmitIn := {}) : List C.Item :=
  (EmitC.cItems (fun _ => .ok "tag") (DeclFacts.program .lp64 { decls := [d] }) e).toOption.getD []

def switched (d : Decl) (e : EmitC.EmitIn := {}) : Bool :=
  let is := items d e
  !is.isEmpty && (String.join (is.map C.Item.print)).contains "switch ("

def agrees (d : Decl) (args : List Interp.OV) : Bool :=
  let is := items d
  let ir := Interp.run { decls := declMap [d], counted := true } d.name args
  let c := C.run (C.Item.fns is) (fun _ => none) {} {} "tag" (d.params.map fun p => d.borrowed.contains p.1) args 10000 1000
  C.modelled? is && (C.Item.fns is).all (·.parses) && ir.result.isOk &&
    c.obs == (ir.result.toOption, ir.panics.size, ir.out, ir.leaked)

def arm (i n : Nat) (other : Operand := 1) : Nat × Code :=
  let v := 10 + 3*i
  (i, .let v (.internal) false (.lit (.nat n)) <|
      .let (v+1) .usize false (.lit (.int .usize n)) <|
      .let (v+2) .usize false (.var (.of (v+1))) <|
      .jmp 1 [.of (v+2), other])

def joined (alts : List (Nat × Code)) (dflt : Option Code := none) : Decl :=
  { name := `tag, formals := [{ x := 0, tl := .u8 }, { x := 1, tl := .usize }, { x := 5, tl := .internal, borrowed := true }], ret := .usize,
    body := .jp 1 [(2, .usize), (3, .usize)] {}
      (.let 4 .usize false (.arith .add 2 3) (.ret 4)) (.cases 0 alts dflt) }

def ordered := joined [arm 0 0, arm 1 1, arm 2 2]
def shuffled := joined [arm 1 1, arm 2 2, arm 0 0]

#guard !switched ordered && !switched shuffled
#guard [0, 1, 2].all fun i => agrees shuffled [.int i, .int 13, .ctor 2 [.box 3] []]
#guard switched ordered { opts.certify := true }
#guard switched ordered { prof := some [] }
#guard switched (joined [arm 0 0, arm 1 2, arm 2 1])
#guard switched (joined [arm 0 0, arm 2 2])
#guard switched (joined [arm 0 0, arm 1 1, arm 1 1])
#guard switched (joined [arm 0 0, arm 1 1] (some (arm 2 2).2))
#guard switched (joined [arm 0 0, arm 1 1, arm 2 2 17])
#guard switched (joined [arm 0 0, arm 1 1, (2, .let 6 .usize false (.lit (.int .usize 2)) (.ret 6))])
#guard switched (joined [arm 0 0, arm 1 1, (2, .inc 5 1 (.dec 5 (arm 2 2).2))])
#guard switched (joined [arm 0 0, arm 1 1, (2, .let 6 (.internal) false (.proj (.obj 0) 5) (arm 2 2).2)])

def direct (t : Ty) (n : Nat) : Decl :=
  { name := `tag, formals := [{ x := 0, tl := (.stated .anyTy t), borrowed := t == .obj }], ret := .internal,
    body := .cases 0 ((List.range n).map fun i =>
      (i, .let (i+1) (.internal) false (.lit (.nat i)) (.ret (.of (i+1))))) none }

#guard !switched (direct .u16 257)
#guard agrees (direct .u16 257) [.int 256]
#guard switched (direct .u8 257)
#guard !switched (direct .obj 3)
#guard agrees (direct .obj 3) [.ctor 2 [] [16]]
#guard agrees (direct .obj 3) [.box 1]
