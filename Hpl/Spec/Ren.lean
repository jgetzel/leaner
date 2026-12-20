module

public import Hpl.Sem.Interp
public import Hpl.Spec.Oracle

public section

namespace Hpl.Pass.Ren
open Hpl.Interp

variable {S : Share} {K : Nat}

def ren (ι : Nat → Nat) : Val → Val
  | .ref a => .ref (ι a)
  | .struct fs => .struct (fs.map (ren ι))
  | .sum t fs => .sum t (fs.map (ren ι))
  | v => v

def Bnd (n : Nat) (v : Val) : Prop := ∀ a ∈ v.refs, a < n

def oren (ι : Nat → Nat) : Obj → Obj
  | .ctor t os d => .ctor t (os.map (ren ι)) d
  | .arr xs => .arr (xs.map (ren ι))
  | .sarr e xs => .sarr e (xs.map (ren ι))
  | .clo f k xs => .clo f k (xs.map (ren ι))
  | .mref v => .mref (ren ι v)
  | o => o

def OBnd (n : Nat) (o : Obj) : Prop := ∀ v ∈ o.children, Bnd n v

def Ext (ι ι' : Nat → Nat) (n : Nat) : Prop := ∀ a < n, ι' a = ι a

theorem Bnd.mono {n n' : Nat} {v : Val} (h : Bnd n v) (hn : n ≤ n') : Bnd n' v :=
  fun a ha => Nat.lt_of_lt_of_le (h a ha) hn

theorem Bnd.of_mem {n : Nat} {fs : Array Val} {v : Val} (h : ∀ a ∈ fs.toList.flatMap Val.refs, a < n) (hv : v ∈ fs) :
    Bnd n v :=
  fun a ha => h a (List.mem_flatMap.2 ⟨v, by simpa using hv, ha⟩)

theorem ren_ext {ι ι' : Nat → Nat} {n : Nat} (he : Ext ι ι' n) : ∀ {v : Val}, Bnd n v → ren ι' v = ren ι v
  | .ref a, h => by simp only [ren, he a (h a (by simp [Val.refs_ref]))]
  | .struct fs, h => by
    simp only [ren, Val.struct.injEq]
    apply Array.map_congr_left
    intro v hv
    exact ren_ext he (Bnd.of_mem (by simpa [Bnd, Val.refs_struct] using h) hv)
  | .sum t fs, h => by
    simp only [ren, Val.sum.injEq, true_and]
    apply Array.map_congr_left
    intro v hv
    exact ren_ext he (Bnd.of_mem (by simpa [Bnd, Val.refs_sum] using h) hv)
  | .int _, _ | .f64 _, _ | .f32 _, _ | .iw _, _ | .box _, _ => by simp [ren]

def Uniq (ι : Nat → Nat) (n a' : Nat) : Prop := ∀ b' < n, ι b' = ι a' → b' = a'

structure Share where
  share : Obj → Bool → Prop
  flags : Bool
  pending : Bool

instance : CoeFun Share (fun _ => Obj → Bool → Prop) := ⟨Share.share⟩

def Strict : Share := ⟨fun o _ => o = .arr #[], true, false⟩

def Pend (S : Share) (ι : Nat → Nat) (st : St) (a' : Nat) : Prop := S.pending = true ∧ st.heap.size + st.steps ≤ ι a'

structure HR (S : Share) (ι : Nat → Nat) (st st' : St) : Prop where
  cellsP : ∀ a' (c' : Cell), st'.heap[a']? = some c' → ¬ Pend S ι st a' → ∃ c, st.heap[ι a']? = some c ∧
    c.obj = oren ι c'.obj ∧ c.freed = c'.freed ∧ OBnd st'.heap.size c'.obj
  flags : S.flags = true → ∀ a' (c' c : Cell), st'.heap[a']? = some c' → st.heap[ι a']? = some c →
    ¬ ((∀ v, c'.obj ≠ .mref v) ∧ S c'.obj c'.persistent) → c.persistent = c'.persistent
  dup : ∀ a' (c' : Cell), st'.heap[a']? = some c' → ¬ Uniq ι st'.heap.size a' →
    (∀ v, c'.obj ≠ .mref v) ∧ S c'.obj c'.persistent
  panics : st.panics = st'.panics
  out : st.out = st'.out
  consts : ∀ k : Lean.Name, st.consts[k]? = (st'.consts[k]?).map (ren ι)
  cbnd : ∀ (k : Lean.Name) v, st'.consts[k]? = some v → Bnd st'.heap.size v
  pbnd : ∀ (a' : Nat) (c' : Cell), st'.heap[a']? = some c' → OBnd st'.heap.size c'.obj

class Rel (α : Type) where
  rel : (Nat → Nat) → Nat → α → α → Prop
  mono : ∀ {ι ι' : Nat → Nat} {n n' : Nat} {x x' : α}, Ext ι ι' n → n ≤ n' → rel ι n x x' → rel ι' n' x x'

theorem Bnd.ren_mono {ι ι' : Nat → Nat} {n n' : Nat} {x x' : Val} (he : Ext ι ι' n) (hn : n ≤ n')
    (h : x = ren ι x' ∧ Bnd n x') : x = ren ι' x' ∧ Bnd n' x' :=
  ⟨h.1.trans (ren_ext he h.2).symm, h.2.mono hn⟩

instance : Rel Val where
  rel ι n x x' := x = ren ι x' ∧ Bnd n x'
  mono := Bnd.ren_mono

def LRel {α : Type} (r : α → α → Prop) : List α → List α → Prop
  | [], [] => True
  | x :: xs, x' :: xs' => r x x' ∧ LRel r xs xs'
  | _, _ => False

theorem LRel.imp {α : Type} {r r' : α → α → Prop} (h : ∀ x x', r x x' → r' x x') :
    ∀ {xs xs' : List α}, LRel r xs xs' → LRel r' xs xs'
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h _ _ h1, LRel.imp h h2⟩

instance [Rel α] : Rel (List α) where
  rel ι n := LRel (Rel.rel ι n)
  mono he hn h := LRel.imp (fun _ _ => Rel.mono he hn) h

structure Pre (S : Share) (K : Nat) (ι : Nat → Nat) (n : Nat) (st st' : St) : Prop where
  hr : HR S ι st st'
  size : n ≤ st'.heap.size
  pos : 1 ≤ K
  steps : K * st.steps ≤ st'.steps

def Frozen (S : Share) (c : Cell) : Prop :=
  (∃ s, c.obj = .str s) ∨ (c.persistent = true ∧ (∀ v, c.obj ≠ .mref v) ∧ S c.obj c.persistent)

def SrcFrozen (c : Cell) : Prop := (∃ s, c.obj = .str s) ∨ (∃ xs, c.obj = .arr xs) ∨ (∃ e xs, c.obj = .sarr e xs)

def SameCell (c c1 : Cell) : Prop := c1.obj = c.obj ∧ c1.freed = c.freed ∧ (c.persistent = true → c1.persistent = true)

def Solid (c : Cell) : Prop := (∀ w, c.obj ≠ .mref w) ∧ ∀ t os d, c.obj = .ctor t os d → ∀ v ∈ os, v.isHole = false

def NotIm (ι : Nat → Nat) (n a : Nat) : Prop := ∀ b' < n, ι b' ≠ a

structure Post (S : Share) (K : Nat) (ι : Nat → Nat) (st st' : St) (ι' : Nat → Nat) (s1 s1' : St) : Prop where
  ext : Ext ι ι' st'.heap.size
  grow : st'.heap.size ≤ s1'.heap.size
  grow_src : st.heap.size ≤ s1.heap.size
  keep : ∀ (a' : Nat) (c' : Cell), st'.heap[a']? = some c' → c'.obj = .arr #[] → c'.freed = false →
    ∃ c1' : Cell, s1'.heap[a']? = some c1' ∧ c1'.obj = .arr #[] ∧ c1'.freed = false
  frame : ∀ (a' : Nat) (c' : Cell), st'.heap[a']? = some c' → Frozen S c' →
    ∃ c1' : Cell, s1'.heap[a']? = some c1' ∧ SameCell c' c1'
  frame_src : ∀ (a : Nat) (c : Cell), st.heap[a]? = some c → SrcFrozen c →
    ∃ c1 : Cell, s1.heap[a]? = some c1 ∧ SameCell c c1
  frame_out : ∀ (a : Nat) (c : Cell), st.heap[a]? = some c → (∀ s, c.obj ≠ .str s) → NotIm ι st'.heap.size a →
    s1.heap[a]? = some c ∧ NotIm ι' s1'.heap.size a
  consts_keep : ∀ (k : Lean.Name) (v : Val), st.consts[k]? = some v → s1.consts[k]? = some v
  hr : HR S ι' s1 s1'
  steps : K * s1.steps ≤ s1'.steps
  pend : S.pending = true → s1.heap.size + s1.steps ≤ st.heap.size + st.steps ∧
    ∀ (a' : Nat) (c' : Cell), st'.heap[a']? = some c' → st.heap.size + st.steps ≤ ι a' → s1'.heap[a']? = some c'
  frame_ctor : ∀ (a' : Nat) (c' : Cell), st'.heap[a']? = some c' → Solid c' →
    ∃ c1' : Cell, s1'.heap[a']? = some c1' ∧ SameCell c' c1'
  frame_ctor_src : ∀ (a : Nat) (c : Cell), st.heap[a]? = some c → Solid c →
    ∃ c1 : Cell, s1.heap[a]? = some c1 ∧ SameCell c c1
  new_im : (∀ o p, ¬ S o p) → ∀ a', st'.heap.size ≤ a' → a' < s1'.heap.size → st.heap.size ≤ ι' a'

def At [Rel α] (S : Share) (K : Nat) (ι : Nat → Nat) (st st' : St) (m m' : M α) : Prop :=
  ∀ v s1, m.run st = .ok (v, s1) → ∃ ι' v' s1', m'.run st' = .ok (v', s1') ∧ Post S K ι st st' ι' s1 s1' ∧
    Rel.rel ι' s1'.heap.size v v'

def RR [Rel α] (S : Share) (K : Nat) (ι : Nat → Nat) (n : Nat) (m m' : M α) : Prop :=
  ∀ st st', Pre S K ι n st st' → At S K ι st st' m m'

def ApRel (S : Share) (K : Nat) (ap ap' : Val → List Val → M Val) : Prop :=
  ∀ ι n f f' xs xs', Rel.rel ι n f f' → Rel.rel ι n xs xs' → RR S K ι n (ap f xs) (ap' f' xs')

def PrimRen (S : Share) (p : Prim) : Prop :=
  ∀ K ap ap', ApRel S K ap ap' → ∀ ι n args args', Rel.rel ι n args args' → RR S K ι n (p ap args) (p ap' args')

section
open Hpl.Oracle Hpl.Interp.Prims

structure RenAssumed (cx : Ctx) : Prop where
  lean : ∀ (s : Lean.Name) (p : Prim), cx.prims[s]? = some p → handMap[s]? = none → PrimRen Strict p

end

end Hpl.Pass.Ren
