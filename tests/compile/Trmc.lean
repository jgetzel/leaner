import Leaner.Annot.Expect
@[noinline, expect decl] def bump : List Nat → List Nat
  | [] => []
  | x :: xs => (x + 1) :: bump xs

@[noinline, expect decl] def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

@[noinline, expect decl] def mapNT (f : Nat → Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => f x :: mapNT f xs

@[noinline, expect decl] def keepOdd : List Nat → List Nat
  | [] => []
  | x :: xs => if x % 2 == 1 then x :: keepOdd xs else keepOdd xs

@[noinline, expect decl] def app (ys : List Nat) : List Nat → List Nat
  | [] => ys
  | x :: xs => x :: app ys xs

@[noinline, expect decl] def ones : Nat → List Nat
  | 0 => []
  | n + 1 => 1 :: ones n

@[noinline, expect decl] def pmap : List Nat → List Nat
  | [] => []
  | x :: xs => (if x % 5 == 3 then panic! s!"pmap {x}" else x * 2) :: pmap xs

inductive Tree where
  | leaf
  | node (l : Tree) (v : Nat) (r : Tree)

@[noinline, expect decl] def Tree.ins (x : Nat) : Tree → Tree
  | .leaf => .node .leaf x .leaf
  | .node l v r => if x < v then .node (l.ins x) v r else if v < x then .node l v (r.ins x) else .node l v r

@[noinline, expect decl] def Tree.inc : Tree → Tree
  | .leaf => .leaf
  | .node l v r => .node l.inc (v + 1) r.inc

def Tree.sum : Tree → Nat
  | .leaf => 0
  | .node l v r => l.sum * 3 + v + r.sum * 5

def Tree.depth : Tree → Nat
  | .leaf => 0
  | .node l _ r => max l.depth r.depth + 1

@[noinline, expect decl] def bump64 : List UInt64 → List UInt64
  | [] => []
  | x :: xs => (x + 1) :: bump64 xs

@[noinline, expect decl] def runSum (acc : Nat) : List Nat → Nat × List Nat
  | [] => (acc, [])
  | x :: xs =>
    let (s, ys) := runSum (acc + x) xs
    (s, (acc + x) :: ys)

structure Pt where
  x : Float
  v : Float

@[expect decl] def pull (a : Pt) : List Pt → Pt × List Pt
  | [] => (a, [])
  | b :: bs =>
    let d := a.x - b.x
    let (a, bs) := pull { a with v := a.v - d } bs
    (a, { b with v := b.v + d } :: bs)

@[noinline, expect decl] partial def pullAll : List Pt → List Pt
  | [] => []
  | b :: bs =>
    let (b, bs) := pull b bs
    { b with x := b.x + b.v } :: pullAll bs

@[noinline, expect decl] def pullEnd (f : Nat → Nat × List Nat) (acc : Nat) : List Nat → Nat × List Nat
  | [] => f acc
  | x :: xs =>
    let (s, ys) := pullEnd f (acc + x) xs
    (s, x :: ys)

@[noinline, expect decl] def count : List Nat → Nat × List Nat
  | [] => (0, [])
  | x :: xs =>
    let (n, ys) := count xs
    (n + 1, x :: ys)

@[noinline] def bitG (a b : Bool) : Bool := panic! s!"bits {a} {b}"
@[noinline, expect decl] def bitList (f : Bool → Bool → Bool) : Nat → List Nat
  | 0 => []
  | n + 1 => let r := bitList f n; Nat.bitwise f n 1 :: r

@[noinline, expect decl] def withRun (k : Nat) : List Nat → List (List Nat)
  | [] => []
  | x :: xs =>
    let l := (List.range (x % 4)).map (· + k)
    let r := withRun k xs
    (k :: l) :: r

@[noinline, expect decl] def pairRun (acc : Nat) : List Nat → Nat × List (List Nat)
  | [] => (acc, [])
  | x :: xs =>
    let l := (List.range (x % 3)).map (· * x)
    let (s, ys) := pairRun (acc + x) xs
    (s, (x :: l) :: ys)

@[noinline, expect decl,
  c "(lean|hpl)_alloc_ctor\\(1, 1, 8\\)" in "^bumpedSum$",
  c "l_bump64___hpl__trmc(___hpl_u)?\\(" in "^bumpedSum$",
  noc "hpl_t[0-9]+_(box|unbox)|_box_uint64|_unbox_uint64" in "fn:l_bumpedSum\\(",
  c "l_bump64___hpl__trmc___hpl__slots\\(" in "^bump64$",
  noc "hpl_t[0-9]+_(box|unbox)" in "^bump64$"]
def bumpedSum (a b : UInt64) : UInt64 :=
  match bump64 [a, b] with
  | x :: y :: _ => x + y
  | _ => 0

@[noinline, expect decl,
  c "(lean|hpl)_alloc_ctor\\(1, 1, 16\\)" in "^pulledHead\\._hpl$",
  c "l_pull___hpl__trmc(___hpl_u)?\\(" in "^pulledHead\\._hpl$",
  noc "hpl_[ts][0-9]+_(box|unbox)" in "^pulledHead\\._hpl$",
  noc "hpl_t[0-9]+_(box|unbox)" in "^pull(\\._hpl)?$"]
def pulledHead (a b : Pt) : Float :=
  let (p, ps) := pull a [a, b]
  match pullAll ps with
  | [] => p.x
  | q :: _ => p.v + q.x

def chkP (ps : List Pt) : Float := ps.foldl (fun g p => g * 0.5 + p.x - p.v) 0

def chk (xs : List Nat) : Nat := xs.foldl (fun g q => (g * 31 + q) % 1000000007) xs.length

@[expect run, exec stack 256,
  herr "^trmc\\tbump\\tbump\\._hpl_trmc\\tsites=1$" under "--explain",
  c "hpl_lbf?_link\\(" in "^bump\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  c "hpl_lbf?_fin\\(" in "^bump\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  noc "= (hpl_)?l_bump\\(" in "^bump\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  herr "^trmc\\tinsertSorted\\tinsertSorted\\._hpl_trmc\\tsites=1$" under "--explain",
  c "hpl_lbf?_link\\(" in "^insertSorted\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  c "hpl_lbf?_fin\\(" in "^insertSorted\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  noc "= (hpl_)?l_insertSorted\\(" in "^insertSorted\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  herr "^trmc\\tmapNT\\tmapNT\\._hpl_trmc\\tsites=1$" under "--explain",
  c "hpl_lbf?_link\\(" in "^mapNT\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  c "hpl_lbf?_fin\\(" in "^mapNT\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  noc "= (hpl_)?l_mapNT\\(" in "^mapNT\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  herr "^trmc\\tkeepOdd\\tkeepOdd\\._hpl_trmc\\tsites=1$" under "--explain",
  c "hpl_lbf?_link\\(" in "^keepOdd\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  c "hpl_lbf?_fin\\(" in "^keepOdd\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  noc "= (hpl_)?l_keepOdd\\(" in "^keepOdd\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  herr "^trmc\\tapp\\tapp\\._hpl_trmc\\tsites=1$" under "--explain",
  c "hpl_lbf?_link\\(" in "^app\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  c "hpl_lbf?_fin\\(" in "^app\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  noc "= (hpl_)?l_app\\(" in "^app\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  herr "^trmc\\tones\\tones\\._hpl_trmc\\tsites=1$" under "--explain",
  c "hpl_lbf?_link\\(" in "^ones\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  c "hpl_lbf?_fin\\(" in "^ones\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  noc "= (hpl_)?l_ones\\(" in "^ones\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  herr "^trmc\\tpmap\\tpmap\\._hpl_trmc\\tsites=1$" under "--explain",
  c "hpl_lbf?_link\\(" in "^pmap\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  c "hpl_lbf?_fin\\(" in "^pmap\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  noc "= (hpl_)?l_pmap\\(" in "^pmap\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  herr "^trmc\\tTree\\.ins\\tTree\\.ins\\._hpl_trmc\\tsites=2$" under "--explain",
  c "hpl_lbf?_link\\(" in "^Tree\\.ins\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  c "hpl_lbf?_fin\\(" in "^Tree\\.ins\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  noc "= (hpl_)?l_Tree_ins\\(" in "^Tree\\.ins\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  herr "^trmc\\tbump64\\tbump64\\._hpl_trmc\\tsites=1$" under "--explain",
  c "hpl_lbf?_link\\(" in "^bump64\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  c "hpl_lbf?_fin\\(" in "^bump64\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  noc "= (hpl_)?l_bump64\\(" in "^bump64\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  herr "^trmc\\trunSum\\trunSum\\._hpl_trmc\\tsites=1\\tpair$" under "--explain",
  c "hpl_lbf?_link\\(" in "^runSum\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  c "hpl_lbf?_fin\\(" in "^runSum\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  noc "= (hpl_)?l_runSum\\(" in "^runSum\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  herr "^trmc\\tpull\\tpull\\._hpl_trmc\\tsites=1\\tpair$" under "--explain",
  c "hpl_lbf?_link\\(" in "^pull\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  c "hpl_lbf?_fin\\(" in "^pull\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  noc "= (hpl_)?l_pull\\(" in "^pull\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  herr "^trmc\\tpullAll\\tpullAll\\._hpl_trmc\\tsites=1$" under "--explain",
  c "hpl_lbf?_link\\(" in "^pullAll\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  c "hpl_lbf?_fin\\(" in "^pullAll\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  noc "= (hpl_)?l_pullAll\\(" in "^pullAll\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  herr "^trmc\\twithRun\\twithRun\\._hpl_trmc\\tsites=1$" under "--explain",
  c "hpl_lbf?_link\\(" in "^withRun\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  c "hpl_lbf?_fin\\(" in "^withRun\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  noc "= (hpl_)?l_withRun\\(" in "^withRun\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  c "hpl_hd = " in "^app\\._hpl_trmc$",
  c "hpl_lbf_link\\(" in "^app\\._hpl_trmc$",
  c "hpl_lbf_fin\\(" in "^app\\._hpl_trmc$",
  noc "hpl_lb_link\\(|hpl_lb_fin\\(" in "^app\\._hpl_trmc$",
  c "hpl_lbf_link\\(" in "^bump\\._hpl_trmc\\._hpl_fast$",
  c "^(_e[0-9]*) = hpl_lbf_out\\(" "…" "l_bump___hpl__trmc___hpl__slow\\(x_[0-9]*, \\1\\.f0, \\1\\.f1\\)" in "^bump\\._hpl_trmc\\._hpl_fast$",
  c "hpl_lbf_link\\(" in "^pullAll\\._hpl_trmc$" × 2,
  c "hpl_lbf_fin\\(" in "^pullAll\\._hpl_trmc$" × 2,
  noc "hpl_lb_link\\(|hpl_lb_fin\\(" in "^pullAll\\._hpl_trmc$",
  herr "^trmc\\tpullEnd\\tkept\\ta path returns a pair that is not built in the function$" under "--explain",
  herr "^trmc\\tTree.inc\\tkept\\tanother call of itself is left" under "--explain",
  herr "^trmc\\tcount\\tcount\\._hpl_trmc\\tsites=1\\tpair$" under "--explain",
  c "hpl_lbf?_link\\(" in "^count\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  c "hpl_lbf?_fin\\(" in "^count\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  noc "= (hpl_)?l_count\\(" in "^count\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  herr "^trmc\\tbitList\\t" under "--explain" × 0,
  herr "^trmc\\tpairRun\\t" under "--explain" × 0,
  c "^(x_[0-9]+) = lean_ctor_get_uint64\\((x_[0-9]+), sizeof\\(void\\*\\)\\*1\\);" "…" "^(x_[0-9]+) = \\2;" "…" "^(x_[0-9]+) = lean_uint64_add\\(\\1, " "…" "^(x_[0-9]+) = \\3;" "^lean_ctor_set_uint64\\(\\5, sizeof\\(void\\*\\)\\*1, \\4\\);" "= hpl_lbf_link\\(.*, \\5, x_[0-9]+\\);$" in "^bump64\\._hpl_trmc$",
  noc "^lean_ctor_set\\(|_alloc_ctor\\(|HPL_RESET_COPY\\(|_box(_reuse)?_uint64|_unbox_uint64" in "^bump64\\._hpl_trmc$",
  c "= \\(\\(size_t\\)UINT64_C\\(0\\)\\);" in "^bump64\\._hpl_trmc$",
  c "switch \\(hpl_tag1\\(x_[0-9]*, 1, 0, 1\\)\\)" in "^bump64\\._hpl_trmc$",
  noc "lean_obj_tag\\(" in "^bump64\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  c "= \\(\\*\\((hpl_s[0-9]+)\\*\\).*lean_ctor_obj_cptr\\(x_[0-9]+\\) \\+ sizeof\\(void\\*\\)\\*1" "…" "^\\(\\*\\(\\1\\*\\).*lean_ctor_obj_cptr\\((x_[0-9]+)\\) \\+ sizeof\\(void\\*\\)\\*1\\)\\) = x_[0-9]+;" "= hpl_lbf_link\\(.*, \\2, x_[0-9]+\\);$" in "^pull\\._hpl_trmc$",
  noc "^lean_ctor_set\\(|_alloc_ctor\\(1, 2, 0\\)|HPL_RESET_COPY\\(x_[0-9]+, 1, 2, 0\\)|hpl_s[0-9]+_(box|unbox)" in "^pull\\._hpl_trmc$",
  c "= \\(\\(size_t\\)UINT64_C\\(0\\)\\);" in "^pull\\._hpl_trmc$",
  c "switch \\(hpl_tag1\\(x_[0-9]*, 1, 0, 1\\)\\)" in "^pull\\._hpl_trmc$",
  noc "lean_obj_tag\\(" in "^pull\\._hpl_trmc(\\._hpl[a-z_]*)*$",
  herr "^nest\\tpullAll\\._hpl_trmc\\tpull\\._hpl_trmc\\tinlined" under "--explain",
  noc "l_pull(_[a-zA-Z0-9_]+)?\\(" in "^pullAll(\\._hpl_fuse_[0-9]+)?\\._hpl_trmc",
  noc "l_pull(_[a-zA-Z0-9_]+)?\\(" in "fn:double (hpl_)?l_pullAll___hpl__fuse_",
  c "^x_[0-9]* = (lean|hpl)_alloc_ctor\\(1, 2, 0\\);$" in "^bump\\._hpl_trmc",
  noc "if \\(lean_is_scalar\\(x_[0-9]*\\)\\) \\{$" "^x_[0-9]* = (lean|hpl)_alloc_ctor" in "^bump\\._hpl_trmc",
  c "x_[0-9]* = HPL_RESET_COPY\\(x_[0-9]*, 1, 2, 0\\);" in "^keepOdd\\._hpl_trmc",
  c "lean_free_object\\(" in "^keepOdd\\._hpl_trmc",
  noc "_alloc_ctor" in "^keepOdd\\._hpl_trmc",
  c "(lean|hpl)_alloc_ctor\\(1, 2, 0\\)" in "^ones\\._hpl_trmc",
  noc "_hpl_+trmc" under "-Z disable=trmc",
  c "= (hpl_)?l_bump\\(" in "^bump$" under "-Z disable=trmc",
  oracle "^oracle\\tsummary\\t.*\\tlb_fns=[1-9][0-9]*\\tlb_refused=0\\t" under "-T no-roots",
  oracle "^oracle\\tlb\\t" under "-T no-roots" × 0]
def main : IO Unit := do
  let xs := (List.range 20).map (· * 7 % 11)
  IO.println (bump xs)
  IO.println (bump [])
  IO.println (bump [1, 2, 4611686018427387904, 3, 1180591620717411303424, 4])
  let ys := bump xs
  IO.println (chk xs, chk ys)
  IO.println (xs.foldl (fun acc x => insertSorted x acc) [])
  IO.println (mapNT (· * 3 + 1) xs)
  IO.println (keepOdd xs, keepOdd [2, 4], keepOdd [1])
  IO.println (app xs [1, 2, 3], app [] [], app [9] [])
  let zs := app xs [5]
  IO.println (chk xs, chk zs)
  IO.println (ones 5, ones 0)
  IO.println (pmap xs)
  let t := xs.foldl (fun t x => t.ins x) Tree.leaf
  IO.println (t.sum, t.depth, t.inc.sum, (t.ins 100).sum, t.sum)
  IO.println (bump64 [1, 2, 0xFFFFFFFFFFFFFFFF])
  IO.println (bumpedSum 5 0xFFFFFFFFFFFFFFFF)
  IO.println (pulledHead ⟨1, 2⟩ ⟨3, 4⟩)
  let big := List.range 100000
  IO.println (chk (bump big), chk (app big big), chk (keepOdd big), chk (mapNT (· + 2) big), (ones 100000).length, chk (insertSorted 100000 big))
  let deep := (List.range 1000).foldl (fun t x => t.ins x) Tree.leaf |>.inc
  IO.println ((deep.ins 100000 |>.ins 7).sum % 1000000007)
  IO.println (runSum 0 xs, runSum 5 [], (runSum 1 big).1, chk (runSum 1 big).2)
  let (s, rs) := runSum 0 xs
  IO.println (s, chk xs, chk rs)
  let ps := (List.range 7).map fun i => ({ x := i.toFloat * 1.5, v := 0.25 * (i % 3).toFloat } : Pt)
  let (a, qs) := pull { x := 2, v := 1 } ps
  IO.println (a.x, a.v, chkP qs, chkP ps, (pull a []).2.length)
  IO.println (chkP (pullAll ps), chkP (pullAll (pullAll qs)), chkP ps, (pullAll []).length)
  let bigP := big.map fun i => ({ x := (i % 17).toFloat, v := 1 } : Pt)
  IO.println ((pull { x := 3, v := 0 } bigP).1.v, chkP (pull { x := 3, v := 0 } bigP).2, chkP (pullAll (bigP.take 300)))
  IO.println (pullEnd (fun n => (n * 2, [n])) 1 xs, (count xs).1, chk (count big).2)
  IO.println (bitList bitG 4)
  IO.println (withRun 3 xs, withRun 0 [], pairRun 1 xs, pairRun 2 [])
  IO.println ((withRun 1 big).length, (pairRun 0 (big.take 200)).1)
