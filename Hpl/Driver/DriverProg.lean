module

public import Hpl.Spec.Driver

public section

namespace Hpl.Driver
open Hpl.Spec.Driver

inductive Prog (E : Effects) (α : Type) where
  | pure (a : α)
  | node (p : String) (k : Node → Prog E α)
  | realPath (p : String) (k : Option String → Prog E α)
  | getEnv (v : String) (k : Option String → Prog E α)
  | call (o : E.Op) (k : E.Ans o → Prog E α)
  | writeFile (p : String) (b : ByteArray) (k : Prog E α)
  | mkdir (p : String) (k : Prog E α)
  | remove (p : String) (k : Prog E α)
  | print (err : Bool) (line : String) (k : Prog E α)
  | mark (name : String) (k : Unit → Prog E α)
  | printTimed (err : Bool) (line : (String → Nat) → String) (k : Prog E α)
  | writeDeclared (p : String) (render : List (Input E) → ByteArray) (k : Prog E α)

namespace Prog

variable {E : Effects}

def bind {α β : Type} : Prog E α → (α → Prog E β) → Prog E β
  | .pure a, f => f a
  | .node p k, f => .node p fun n => bind (k n) f
  | .realPath p k, f => .realPath p fun r => bind (k r) f
  | .getEnv v k, f => .getEnv v fun e => bind (k e) f
  | .call o k, f => .call o fun b => bind (k b) f
  | .writeFile p b k, f => .writeFile p b (bind k f)
  | .mkdir p k, f => .mkdir p (bind k f)
  | .remove p k, f => .remove p (bind k f)
  | .print e l k, f => .print e l (bind k f)
  | .mark n k, f => .mark n fun u => bind (k u) f
  | .printTimed e l k, f => .printTimed e l (bind k f)
  | .writeDeclared p r k, f => .writeDeclared p r (bind k f)

instance : Monad (Prog E) where
  pure := .pure
  bind := bind

structure Run (E : Effects) where
  marks : List (String × Nat) := []
  declRev : List (Input E) := []

def Run.time (r : Run E) (n : String) : Nat := ((r.marks.lookup n).getD 0)

def declareAll {m : Type → Type} [Monad m] [DriverIO E m] : List (Input E) → m Unit
  | [] => Pure.pure ()
  | i :: is => do DriverIO.declare i; declareAll is

@[inline] def declaring {m : Type → Type} [Monad m] [DriverIO E m] {β : Type} (r : Run E) (is : List (Input E)) (k : Run E → m β) : m β := do
  declareAll is; k { r with declRev := is.reverseAux r.declRev }

def interp {m : Type → Type} [Monad m] [DriverIO E m] {α : Type} : Run E → Prog E α → m α
  | _, .pure a => Pure.pure a
  | r, .node p k => declaring r [.path p] fun r => do interp r (k (← DriverIO.node E p))
  | r, .realPath p k => declaring r [.real p] fun r => do interp r (k (← DriverIO.realPath E p))
  | r, .getEnv v k => declaring r [.env v] fun r => do interp r (k (← DriverIO.getEnv E v))
  | r, .call o k => do let a ← DriverIO.call o; declaring r (.call o :: a.2.map .path) fun r => interp r (k a.1)
  | r, .writeFile p b k => do DriverIO.writeFile E p b; interp r k
  | r, .mkdir p k => do DriverIO.mkdir E p; interp r k
  | r, .remove p k => do DriverIO.remove E p; interp r k
  | r, .print e l k => do DriverIO.print E e l; interp r k
  | r, .mark n k => do let t ← DriverIO.clock E; interp { r with marks := (n, t) :: r.marks } (k ())
  | r, .printTimed e l k => do DriverIO.print E e (l r.time); interp r k
  | r, .writeDeclared p f k => do DriverIO.writeFile E p (f r.declRev.reverse); interp r k

@[inline] def run {m : Type → Type} [Monad m] [DriverIO E m] {α : Type} (x : Prog E α) : m α := interp {} x

end Prog

variable {E : Effects}

def node (p : String) : Prog E Node := .node p .pure
def realPath (p : String) : Prog E (Option String) := .realPath p .pure
def getEnv (v : String) : Prog E (Option String) := .getEnv v .pure
def call (o : E.Op) : Prog E (E.Ans o) := .call o .pure
def writeFile (p : String) (b : ByteArray) : Prog E Unit := .writeFile p b (.pure ())
private def mkdir (p : String) : Prog E Unit := .mkdir p (.pure ())
def remove (p : String) : Prog E Unit := .remove p (.pure ())
def print (err : Bool) (line : String) : Prog E Unit := .print err line (.pure ())
def mark (name : String) : Prog E Unit := .mark name fun _ => .pure ()
def printTimed (err : Bool) (line : (String → Nat) → String) : Prog E Unit := .printTimed err line (.pure ())
def writeDeclared (p : String) (render : List (Input E) → ByteArray) : Prog E Unit := .writeDeclared p render (.pure ())

end Hpl.Driver
