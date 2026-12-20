import Leaner.Annot.Expect
structure V where
  x : Float
  y : Float

structure P where
  pos : V
  k : UInt8
  w : UInt32
  m : Float

@[expect decl,
  variant "--strict"]
def mk (n : Nat) (acc : List P) : List P :=
  match n with
  | 0 => acc
  | n + 1 => mk n (⟨⟨n.toFloat, 0.5⟩, n.toUInt8, n.toUInt32 * 3, 1.5⟩ :: acc)

@[expect decl,
  c "(lean|hpl)_alloc_ctor\\(1, 1, 32\\)" in "^step\\._hpl_trmc\\._hpl_cp_[0-9]+$",
  c "= \\(\\*\\((hpl_s[0-9]+)\\*\\)\\(\\(char\\*\\)lean_ctor_obj_cptr\\(x_[0-9]+\\) \\+ sizeof\\(void\\*\\)\\*1\\)\\);" "…" "^\\(\\*\\(\\1\\*\\)\\(\\(char\\*\\)lean_ctor_obj_cptr\\((x_[0-9]+)\\) \\+ sizeof\\(void\\*\\)\\*1\\)\\) = x_[0-9]+;" "= hpl_lbf_link\\(.*, \\2, x_[0-9]+\\);$" in "^step\\._hpl_trmc\\._hpl_cp_[0-9]+$",
  noc "^lean_ctor_set\\(|hpl_s[0-9]*_(box|unbox)|(lean|hpl)_alloc_ctor\\(1, 2, 0\\)" in "^step\\._hpl_trmc\\._hpl_cp_[0-9]+$",
  c "= \\(\\*\\((hpl_s[0-9]+)\\*\\)\\(\\(char\\*\\)lean_ctor_obj_cptr\\(x_[0-9]+\\) \\+ sizeof\\(void\\*\\)\\*1\\)\\);" "…" "^\\(\\*\\(\\1\\*\\)\\(\\(char\\*\\)lean_ctor_obj_cptr\\((x_[0-9]+)\\) \\+ sizeof\\(void\\*\\)\\*1\\)\\) = x_[0-9]+;" "= hpl_lbf_link\\(.*, \\2, x_[0-9]+\\);$" in "^step\\._hpl_trmc$" under "-Z disable=fuse",
  noc "_alloc_ctor\\(|HPL_RESET_COPY\\(" in "^step\\._hpl_trmc$" under "-Z disable=fuse",
  noc "^lean_ctor_set\\(|hpl_s[0-9]*_(box|unbox)" in "^step\\._hpl_trmc$" under "-Z disable=fuse",
  c "(lean|hpl)_alloc_ctor\\(1, 2, 0\\)" under "-Z disable=cellstruct",
  noc "(lean|hpl)_alloc_ctor\\(1, 1, 32\\)" under "-Z disable=cellstruct"]
def step (dt : Float) : List P → List P
  | [] => []
  | p :: ps => { p with pos := ⟨p.pos.x + dt * p.m, p.pos.y - dt⟩, w := p.w + 1 } :: step dt ps

@[expect decl,
  c "(lean|hpl)_alloc_ctor\\(1, 1, 32\\)|HPL_RESET_COPY\\(x_[0-9]*, 1, 1, 32\\)" in "^pull\\._hpl_t\\._hpl_cp_[0-9]+$",
  c "= \\(\\*\\((hpl_s[0-9]+)\\*\\)\\(\\(char\\*\\)lean_ctor_obj_cptr\\(x_[0-9]+\\) \\+ sizeof\\(void\\*\\)\\*1\\)\\);" "…" "^\\(\\*\\(\\1\\*\\)\\(\\(char\\*\\)lean_ctor_obj_cptr\\((x_[0-9]+)\\) \\+ sizeof\\(void\\*\\)\\*1\\)\\) = x_[0-9]+;" "^lean_ctor_set\\(\\2, 0, x_[0-9]+\\);" in "^pull\\._hpl_t\\._hpl_cp_[0-9]+$",
  noc "hpl_s[0-9]*_(box|unbox)|(lean|hpl)_alloc_ctor\\(1, 2, 0\\)" in "^pull\\._hpl_t\\._hpl_cp_[0-9]+$",
  c "= \\(\\*\\((hpl_s[0-9]+)\\*\\)\\(\\(char\\*\\)lean_ctor_obj_cptr\\(x_[0-9]+\\) \\+ sizeof\\(void\\*\\)\\*1\\)\\);" "…" "^\\(\\*\\(\\1\\*\\)\\(\\(char\\*\\)lean_ctor_obj_cptr\\((x_[0-9]+)\\) \\+ sizeof\\(void\\*\\)\\*1\\)\\) = x_[0-9]+;" "^lean_ctor_set\\(\\2, 0, x_[0-9]+\\);" in "^pull\\._hpl_t$" under "-Z disable=fuse",
  noc "_alloc_ctor\\(|HPL_RESET_COPY\\(" in "^pull\\._hpl_t$" under "-Z disable=fuse",
  noc "hpl_s[0-9]*_(box|unbox)|(lean|hpl)_alloc_ctor\\(1, 2, 0\\)" in "^pull\\._hpl_t$" under "-Z disable=fuse"]
def pull (a : P) : List P → P × List P
  | [] => (a, [])
  | b :: bs =>
    let a := { a with m := a.m + b.pos.x, k := a.k + b.k }
    let (a, bs) := pull a bs
    (a, { b with m := b.m - a.pos.y } :: bs)

@[noinline, expect decl,
  noc "hpl_t[0-9]+_(box|unbox)" in "^(step|pull)(\\._hpl)?$",
  c "l_step___hpl__trmc(___hpl_u)?\\(" in "^stepPair\\._hpl$" under "-Z disable=fuse",
  c "l_pull___hpl__t(___hpl_u)?\\(" in "^stepPair\\._hpl$" under "-Z disable=fuse"]
def stepPair (dt : Float) (p q : P) : Float :=
  match step dt [p, q] with
  | a :: b :: _ =>
    let (a, bs) := pull a [b]
    match bs with
    | [] => a.m
    | b :: _ => a.m + b.m
  | _ => 0

@[expect decl]
def total (acc : Float) : List P → Float
  | [] => acc
  | p :: ps => total (acc * 0.5 + p.pos.x + p.pos.y + p.k.toFloat + p.w.toFloat + p.m) ps

inductive T where
  | leaf (p : P) (tag : UInt16)
  | node (l : T) (v : V) (r : T) (c : UInt8)

@[expect decl]
def grow (d : Nat) (s : Float) : T :=
  match d with
  | 0 => .leaf ⟨⟨s, s * 2⟩, 7, 9, s + 1⟩ 300
  | d + 1 => .node (grow d (s + 1)) ⟨s, -s⟩ (grow d (s * 3)) d.toUInt8

@[expect decl,
  c "(lean|hpl)_alloc_ctor\\(0, 0, 34\\)" in "^bumpT\\._hpl$",
  c "(lean|hpl)_alloc_ctor\\(1, 2, 17\\)" in "^bumpT\\._hpl$",
  noc "hpl_s[0-9]*_(box|unbox)" in "^bumpT\\._hpl$"]
def bumpT : T → T
  | .leaf p tag => .leaf { p with m := p.m + 1 } (tag + 1)
  | .node l v r c => .node (bumpT l) ⟨v.y, v.x⟩ (bumpT r) (c + 1)

@[expect decl]
def sumT : T → Float
  | .leaf p tag => p.pos.x + p.pos.y + p.m + p.k.toFloat + p.w.toFloat + tag.toFloat
  | .node l v r c => sumT l + v.x * 2 + v.y + sumT r + c.toFloat

@[expect run]
def main (args : List String) : IO Unit := do
  let l := mk 300 []
  let l1 := step 0.25 l
  IO.println s!"list {total 0 l} {total 0 l1} {total 0 (step 0.5 l1)} {(mk 100000 []).length}"
  let (a, r) := pull ⟨⟨1, 2⟩, 3, 4, 5⟩ l
  IO.println (stepPair (0.25 + args.length.toFloat) a { a with m := 0.5 })
  IO.println s!"pull {a.m} {a.k} {total 0 r} {(pull a []).2.length}"
  IO.println s!"lean {(step 1 (mk 3 [])).map fun p => (p.pos.x, p.pos.y, p.k, p.w, p.m)}"
  let t := grow 6 1
  IO.println s!"tree {sumT t} {sumT (bumpT t)} {sumT (bumpT (bumpT (grow 2 0.5)))}"
  match bumpT (grow 1 2) with
  | .node (.leaf p tag) v _ c => IO.println s!"lean {p.m} {p.w} {tag} {v.x} {v.y} {c}"
  | _ => IO.println "?"
