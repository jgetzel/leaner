module

public section

namespace Hpl.Spec.Driver

inductive Node where
  | absent
  | file (bytes : ByteArray)
  | dir

structure Effects where
  Op : Type
  Ans : Op → Type
  nonempty : ∀ o, Nonempty (Ans o)

inductive Tool (α : Type) where
  | done (a : α)
  | read (p : String) (k : Node → Tool α)

def Tool.walk {α : Type} (look : String → Node) : Tool α → α × List String
  | .done a => (a, [])
  | .read p k => let r := (k (look p)).walk look; (r.1, p :: r.2)

inductive Input (E : Effects) where
  | path (p : String)
  | env (v : String)
  | real (p : String)
  | call (o : E.Op)

structure World (E : Effects) where
  node : String → Node
  env : String → Option String
  real : String → Option String
  call : (o : E.Op) → Tool (E.Ans o)
  clock : Nat → Nat

def World.Agree {E : Effects} (w w' : World E) : Input E → Prop
  | .path p => w.node p = w'.node p
  | .env v => w.env v = w'.env v
  | .real p => w.real p = w'.real p
  | .call o => w.call o = w'.call o

structure St (E : Effects) where
  writes : String → Option Node
  clocks : Nat
  declared : List (Input E)
  printed : List (Bool × String)

def St.init {E : Effects} : St E := { writes := fun _ => none, clocks := 0, declared := [], printed := [] }

def St.node {E : Effects} (w : World E) (s : St E) (p : String) : Node := (s.writes p).getD (w.node p)

class DriverIO (E : Effects) (m : Type → Type) where
  node : String → m Node
  realPath : String → m (Option String)
  getEnv : String → m (Option String)
  call : (o : E.Op) → m (E.Ans o × List String)
  clock : m Nat
  writeFile : String → ByteArray → m Unit
  mkdir : String → m Unit
  remove : String → m Unit
  print : Bool → String → m Unit
  declare : Input E → m Unit

abbrev Model (E : Effects) := ReaderT (World E) (StateM (St E))

def upd (f : String → Option Node) (p : String) (n : Node) : String → Option Node := fun q => if q = p then some n else f q

instance {E : Effects} : DriverIO E (Model E) where
  node p := do return (← get).node (← read) p
  realPath p := do return (← read).real p
  getEnv v := do return (← read).env v
  call o := do let s ← get; let w ← read; return (w.call o).walk (s.node w)
  clock := do let s ← get; set { s with clocks := s.clocks + 1 }; return (← read).clock s.clocks
  writeFile p b := modify fun s => { s with writes := upd s.writes p (.file b) }
  mkdir p := modify fun s => { s with writes := upd s.writes p .dir }
  remove p := modify fun s => { s with writes := upd s.writes p .absent }
  print e l := modify fun s => { s with printed := s.printed ++ [(e, l)] }
  declare i := modify fun s => { s with declared := s.declared ++ [i] }

def DeclaredInputs {E : Effects} (run : {m : Type → Type} → [Monad m] → [DriverIO E m] → List String → m UInt32) : Prop :=
  ∀ (args : List String) (w w' : World E),
    let r := ((run (m := Model E) args).run w).run St.init
    let r' := ((run (m := Model E) args).run w').run St.init
    (∀ i ∈ r.2.declared, w.Agree w' i) →
      r.1 = r'.1 ∧ r.2.declared = r'.2.declared ∧ r.2.writes = r'.2.writes

end Hpl.Spec.Driver
