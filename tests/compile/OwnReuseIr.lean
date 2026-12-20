import Hpl.Pass.RcCheck
open Hpl

def tokA : Decl :=
  { name := `tokA, formals := [{ x := 0, tl := (.internal) }], ret := (.internal),
    body := .let 1 (.internal) false (.reset 2 0 []) <| .inc 1 1 <| .let 2 (.internal) false (.reuse 1 0 2 0 0 false [(.obj 0, 1)]) <| .dec 2 <|
      .let 3 (.internal) false (.lit (.nat 7)) (.ret 3) }
def movB : Decl :=
  { name := `movB, formals := [{ x := 0, tl := (.internal) }, { x := 1, tl := (.internal) }], ret := (.internal),
    body := .let 2 (.internal) false (.reset 2 0 [(0, 1)]) <| .dec 2 <| .dec 1 <| .dec 1 <| .let 3 (.internal) false (.lit (.nat 7)) (.ret 3) }
def tokC : Decl :=
  { name := `tokC, formals := [{ x := 0, tl := (.internal) }], ret := (.internal), body := .let 1 (.internal) false (.reset 2 0 []) (.ret 1) }

def reuse2 : Decl :=
  { name := `reuse2, formals := [{ x := 0, tl := (.internal) }, { x := 1, tl := (.internal) }, { x := 2, tl := (.internal) }], ret := (.internal),
    body := .let 3 (.internal) false (.reset 2 0 []) <| .let 4 (.internal) false (.reuse 3 1 2 0 0 false [(.obj 0, 1), (.obj 1, 2)]) (.ret 4) }
def swap : Decl :=
  { name := `swap, formals := [{ x := 0, tl := (.internal) }], ret := (.internal),
    body := .let 1 (.internal) false (.proj (.obj 0) 0) <| .let 2 (.internal) false (.proj (.obj 1) 0) <| .inc 2 1 <|
      .let 3 (.internal) false (.reset 2 0 [(0, 1)]) <| .let 4 (.internal) false (.reuse 3 1 2 0 0 false [(.obj 0, 2), (.obj 1, 1)]) (.ret 4) }
def oneSide : Decl :=
  { name := `oneSide, formals := [{ x := 0, tl := (.internal) }, { x := 1, tl := (.internal) }, { x := 2, tl := (.internal) }], ret := (.internal),
    body := .let 3 (.internal) false (.reset 2 0 []) <| .cases 2
      [(0, .inc 1 1 <| .let 4 (.internal) false (.reuse 3 1 2 0 0 false [(.obj 0, 1), (.obj 1, 1)]) <| .dec 2 (.ret 4)),
       (1, .dec 3 <| .dec 2 (.ret 1))] none }
def across : Decl :=
  { name := `across, formals := [{ x := 0, tl := (.internal) }, { x := 1, tl := (.internal) }, { x := 2, tl := (.internal) }, { x := 3, tl := (.internal) }], ret := (.internal),
    body := .let 4 (.internal) false (.reset 1 0 []) <|
      .jp 1 [(5, (.internal))] (.ofCounts [1]) (.let 6 (.internal) false (.reuse 4 1 1 0 0 false [(.obj 0, 5)]) (.ret 6)) <|
      .cases 3 [(0, .dec 2 (.dec 3 (.jmp 1 [1]))), (1, .dec 1 (.dec 3 (.jmp 1 [2])))] none }

def twice : Decl :=
  { reuse2 with
    name := `twice
    body := .let 3 (.internal) false (.reset 2 0 []) <| .let 4 (.internal) false (.reuse 3 1 2 0 0 false [(.obj 0, 1), (.obj 1, 2)]) <| .dec 3 (.ret 4) }
def unused : Decl :=
  { name := `unused, formals := [{ x := 0, tl := (.internal) }], ret := (.internal),
    body := .let 1 (.internal) false (.reset 2 0 []) <| .let 2 (.internal) false (.lit (.nat 7)) (.ret 2) }
def jmpLeak : Decl :=
  { across with
    name := `jmpLeak
    body := .let 4 (.internal) false (.reset 1 0 []) <| .jp 1 [(5, (.internal))] (.ofCounts [1]) (.ret 5) <|
      .cases 3 [(0, .dec 2 (.dec 3 (.jmp 1 [1]))), (1, .dec 1 (.dec 3 (.jmp 1 [2])))] none }
def movTwice : Decl :=
  { swap with
    name := `movTwice
    body := .let 1 (.internal) false (.proj (.obj 0) 0) <| .let 2 (.internal) false (.proj (.obj 0) 0) <|
      .let 3 (.internal) false (.reset 2 0 [(0, 1), (0, 2)]) <| .let 4 (.internal) false (.reuse 3 1 2 0 0 false [(.obj 0, 2), (.obj 1, 1)]) (.ret 4) }
def storeOld : Decl :=
  { name := `storeOld, formals := [{ x := 0, tl := (.internal) }], ret := (.internal),
    body := .let 1 (.internal) false (.reset 1 0 []) <| .let 2 (.internal) false (.reuse 1 1 1 0 0 false [(.obj 0, 0)]) (.ret 2) }

def why (ds : List Decl) : List (Lean.Name × String) := (RcCheck.program { decls := ds }).toList

#guard why [reuse2, swap, oneSide, across] == []
#guard why [tokA, movB, tokC] ==
  [(`tokA, "tokens: inc x_1: of the token x_1"),
   (`movB, "tokens: let x_2 := reset 2 x_0 moves x_1 as field 0, which x_0 does not hold in field 0 on this path"),
   (`tokC, "tokens: ret x_1: returns the token")]
#guard why [twice, unused, jmpLeak, movTwice] ==
  [(`twice, "tokens: dec x_3: the token is used already on this path"),
   (`unused, "tokens: ret x_2: the token x_1 is not used on this path"),
   (`jmpLeak, "tokens: jmp 1: the token x_4 is not used on this path"),
   (`movTwice, "tokens: let x_3 := reset 2 x_0 moves a field twice")]
#guard (why [storeOld]).map (·.1) == [`storeOld]
#guard ((why [storeOld]).head?.map (·.2)).any (·.endsWith "(with its reuse undone)")
#guard (RcCheck.linNotes { decls := [reuse2, swap, oneSide, across] }).toList ==
  [(`swap, "moved fields (let x_3)"), (`across, "a token live across a jmp (jp 1: x_4)")]
