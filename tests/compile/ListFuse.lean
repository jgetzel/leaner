import Leaner.Annot.Expect
def P : Nat := 1000000007

@[noinline, expect decl,
  c "^/\\* hpl: " under "-Z enable=wf-strict",
  c "^/\\* hpl: " under "-Z enable=wf-strict -Z no-unbox"] def rangeSum (n : Nat) : Nat := (List.range n).foldl (fun g q => (g * 7 + q) % P) 0
@[noinline, expect decl] def rangeFilter (qs : List Nat) (n : Nat) : List Nat := (List.range n).filter fun c => !qs.contains c
@[noinline, expect decl] def rangeTwice (n : Nat) : Nat × Nat := let r := List.range n; (r.foldl (· + ·) 0, r.length)

@[expect decl] def safe (qs : List Nat) (c : Nat) : Bool :=
  (qs.zip (List.range qs.length)).all fun (q, i) => q != c && q + (i + 1) != c && c + (i + 1) != q

@[noinline, expect decl] def zipIdxSum (qs : List Nat) : Nat := (qs.zip (List.range qs.length)).foldl (fun g (q, i) => g * 31 + q * 3 + i) 0
@[noinline, expect decl] def zipOther (qs : List Nat) (n : Nat) : Nat := (qs.zip (List.range n)).foldl (fun g (q, i) => g * 31 + q * 3 + i) 0
@[noinline, expect decl] def zipTwice (qs : List Nat) : Nat × Nat := let z := qs.zip (List.range qs.length); (z.length, z.foldl (fun g (q, i) => g + q * i) 0)

def extend (n : Nat) (sols : List (List Nat)) : List (List Nat) :=
  sols.flatMap fun qs => ((List.range n).filter (safe qs)).map (· :: qs)

@[noinline, expect decl] def queens (n : Nat) : List (List Nat) := (List.range n).foldl (fun sols _ => extend n sols) [[]]

@[noinline, expect decl] def mapFilter (xs : List Nat) (k : Nat) : List Nat := (xs.filter (· % 3 != k)).map (· * 2 + k)
@[noinline, expect decl] def filterMapSum (xs : List Nat) (k : Nat) : Nat := ((xs.map (· * 2 + k)).filter (· % 3 != k)).foldl (fun g q => (g * 7 + q) % 1000003) 0
@[noinline, expect decl] def flatSum (xss : List (List Nat)) (k : Nat) : List Nat := xss.flatMap fun xs => (xs.filter (· % 2 == k)).map (· + 100)
@[noinline, expect decl] def toListSum (a : Array Nat) (k : Nat) : Nat := (a.filter (· % 3 != k)).toList.foldl (fun g q => g * 7 + q) 0
@[noinline, expect decl] def big (xs : List Nat) : Nat := ((xs.map (· * 18446744073709551629)).filter (· % 2 == 1)).foldl (· + ·) 0
@[noinline, expect decl] def panicky (xs : List Nat) (t : Array Nat) : Nat := (xs.map (fun i => t[i]!)).foldl (fun g q => g * 3 + q) 1
@[noinline, expect decl] def usedTwice (xs : List Nat) (k : Nat) : Nat × Nat := let ys := xs.map (· + k); (ys.foldl (· + ·) 0, ys.length)
@[noinline, expect decl] def callStep (xs : List Nat) (k : Nat) : Nat := (xs.map (· + k)).foldl (fun g q => g * 5 + rangeSum q) 0
@[noinline, expect decl] def exits (xs : List Nat) (k : Nat) : Bool := (xs.map (· + k)).all (· != 7)
@[noinline, expect decl] def anyOver (xs : List Nat) (k : Nat) : Bool := (xs.map (· * k)).any (· == 12)
@[noinline, expect decl] def findOver (xs : List Nat) (k : Nat) : Option Nat := (xs.map (· + k)).find? (· % 5 == 0)
@[noinline, expect decl] def panicFold (xs : List Nat) (t : Array Nat) : Nat := (xs.map (· + 1)).foldl (fun g q => g * 3 + t[q]!) 1
@[expect decl] def half (n : Nat) : Nat := if n < 2 then n else half (n / 2) + 1
@[noinline, expect decl] def exitsCall (xs : List Nat) : Bool := (xs.map half).all (· != 2)
@[noinline] def arrPanicFold (a : Array Nat) (t : Array Nat) : Nat := (a.map (· + 1)).foldl (fun g q => g * 3 + t[q]!) 1
@[noinline, expect decl] def pick (t : Array Nat) (i : Nat) : Nat := t[i]! + 1
@[noinline, expect decl] def bothPanic (xs : List Nat) (t : Array Nat) : Nat :=
  (xs.map (fun i => if i > 5 then (panic! "producer" : Nat) else t[i]!)).foldl (fun g q => g * 3 + (if q % 20 == 0 then (panic! "step" : Nat) else pick t q)) 1
@[noinline, expect decl] def exitsPanic (xs : List Nat) (t : Array Nat) : Bool := (xs.map (fun i => t[i]!)).all (· != 20)
@[expect decl] partial def spin (n : Nat) : Nat := if n < 2 then n else spin (n / 2) + 1
@[noinline, expect decl] def exitsPartial (xs : List Nat) : Bool := (xs.map spin).all (· != 2)
@[noinline, expect decl] def callPartial (xs : List Nat) (t : Array Nat) : Nat := (xs.map (fun i => t[i]!)).foldl (fun g q => g * 3 + spin q) 1

def collectGo (k : Nat) : List Nat → List Nat → List Nat
  | [], acc => acc.reverse
  | x :: xs, acc => if x % 2 == k then collectGo k xs ((x + k) :: acc) else collectGo k xs acc
@[noinline, expect decl] def collect (xs : List Nat) (k : Nat) : List Nat := collectGo k xs []
@[noinline, expect decl] def arrToList (a : Array Nat) (k : Nat) : List Nat := (a.filter (· % 3 != k)).toList
@[noinline, expect decl] def mapFresh (a : Array Nat) (k : Nat) : List Nat := a.toList.map (· * 3 + k)
@[noinline, expect decl] def lensFresh (a : Array String) : List Nat := a.toList.map String.length
@[noinline, expect decl] def mapShared (xs : List Nat) (k : Nat) : List Nat × Nat := (xs.map (· + k), xs.length)
@[noinline, expect decl] def mapMixed (xs : List Nat) (k : Nat) : List Nat × Nat := ((k :: xs).map (· * 2), xs.length)
@[noinline, expect decl] def u64s (xs : List UInt64) (k : UInt64) : List UInt64 := xs.map (· * 3 + k)
structure LPt where
  x : UInt32
  y : UInt32
@[noinline, expect decl] def ptStep (ps : List LPt) (k : UInt32) : List LPt := ps.map fun p => { p with x := p.x + k }
@[noinline, expect decl] def ptRun (n : Nat) (k : UInt32) : UInt32 := Id.run do
  let mut ps := (List.range n).map fun i => ({ x := i.toUInt32, y := 1 } : LPt)
  for _ in [0:3] do ps := ptStep ps k
  return ps.foldl (fun a p => a * 31 + p.x + p.y) 0
@[noinline, expect decl] def panickyList (xs : List Nat) (t : Array Nat) : List Nat := xs.map (fun i => t[i]!)
@[noinline, expect decl] def sharedAfter (xs : List Nat) (k : Nat) : Nat := let ys := collect xs k; (ys ++ ys).foldl (· + ·) ys.length
@[noinline, expect decl] def strOf (a : Array Char) : String := String.ofList a.toList
@[noinline, expect decl] def strOfFilter (a : Array Char) (c : Char) : String := String.ofList (a.filter (· != c)).toList
@[noinline, expect decl] def strKeep (a : Array Char) : String × Nat := let l := a.toList; (String.ofList l, l.length)
unsafe def rawCharImpl (n : UInt32) : Char := unsafeCast n
@[implemented_by rawCharImpl] opaque rawChar (n : UInt32) : Char
@[noinline, expect decl] def zipNext (xs : List Nat) : Nat := ((xs.zip xs.tail).filter fun (a, b) => a < b).length
@[noinline, expect decl] def zipTwo (xs ys : List Nat) : Nat := (xs.zip ys).foldl (fun g (a, b) => g * 31 + a * 3 + b) 0
@[noinline, expect decl] def zipStr (ws : List String) : Nat := ((ws.zip ws.tail).filter fun (a, b) => a < b).length
@[noinline, expect decl] def filterLen (xs : List Nat) (k : Nat) : Nat := (xs.filter (· % 3 != k)).length
@[noinline, expect decl] def mapLen (ws : List String) : Nat := (ws.map (· ++ "!")).length
def peekGo : List Nat → List Nat → List Nat
  | [], acc => acc.reverse
  | x :: xs, acc => peekGo xs ((x + acc.length) :: acc)
@[noinline, expect decl] def peek (xs : List Nat) : List Nat := peekGo xs []

@[expect run,
  c "___hpl__fwd___hpl__fuse__[0-9]" in "rangeSum$",
  noc "List_range(_loop)?(___hpl__lib)?\\(|List_zipWith[A-Za-z0-9_]*redArg(___hpl__lib)?\\(" in "rangeSum$",
  c "___hpl__fwd___hpl__fuse__[0-9]" in "rangeFilter$",
  noc "List_range(_loop)?(___hpl__lib)?\\(|List_zipWith[A-Za-z0-9_]*redArg(___hpl__lib)?\\(" in "rangeFilter$",
  c "___hpl__pull__[0-9]+___hpl__fuse__[0-9]" in "zipIdxSum$",
  noc "List_range(_loop)?(___hpl__lib)?\\(|List_zipWith[A-Za-z0-9_]*redArg(___hpl__lib)?\\(" in "zipIdxSum$",
  c "___hpl__pull__[0-9]+___hpl__fuse__[0-9]" in "zipOther$",
  noc "List_range(_loop)?(___hpl__lib)?\\(|List_zipWith[A-Za-z0-9_]*redArg(___hpl__lib)?\\(" in "zipOther$",
  c "___hpl__pull__[0-9]+___hpl__fuse__[0-9]" in "safe$",
  noc "List_range(_loop)?(___hpl__lib)?\\(|List_zipWith[A-Za-z0-9_]*redArg(___hpl__lib)?\\(" in "safe$",
  c "___hpl__fuse__[0-9]" in "zipNext$",
  noc "List_zipWith[A-Za-z0-9_]*redArg(___hpl__lib)?\\(|List_lengthTR|List_reverse|l_List_(mapTR|filterTR)_loop[A-Za-z0-9_]*spec__[0-9]+\\(" in "zipNext$",
  c "___hpl__fuse__[0-9]" in "zipTwo$",
  noc "List_zipWith[A-Za-z0-9_]*redArg(___hpl__lib)?\\(|List_lengthTR|List_reverse|l_List_(mapTR|filterTR)_loop[A-Za-z0-9_]*spec__[0-9]+\\(" in "zipTwo$",
  c "___hpl__fuse__[0-9]" in "zipStr$",
  noc "List_zipWith[A-Za-z0-9_]*redArg(___hpl__lib)?\\(|List_lengthTR|List_reverse|l_List_(mapTR|filterTR)_loop[A-Za-z0-9_]*spec__[0-9]+\\(" in "zipStr$",
  c "___hpl__(fuse|lb)__[0-9]" in "filterLen$",
  noc "List_zipWith[A-Za-z0-9_]*redArg(___hpl__lib)?\\(|List_lengthTR|List_reverse|l_List_(mapTR|filterTR)_loop[A-Za-z0-9_]*spec__[0-9]+\\(" in "filterLen$",
  c "___hpl__(fuse|lb)__[0-9]" in "mapLen$",
  noc "List_zipWith[A-Za-z0-9_]*redArg(___hpl__lib)?\\(|List_lengthTR|List_reverse|l_List_(mapTR|filterTR)_loop[A-Za-z0-9_]*spec__[0-9]+\\(" in "mapLen$",
  c "___hpl__fuse__[0-9]+" in "mapFilter$",
  noc "l_List_(mapTR|filterTR)_loop[A-Za-z0-9_]*spec__[0-9]+\\(|appendList|l_Array_toList|foldlMUnsafe_fold[A-Za-z0-9_]*spec__[0-9]+\\(" in "mapFilter$",
  c "___hpl__fuse__[0-9]+" in "filterMapSum$",
  noc "l_List_(mapTR|filterTR)_loop[A-Za-z0-9_]*spec__[0-9]+\\(|appendList|l_Array_toList|foldlMUnsafe_fold[A-Za-z0-9_]*spec__[0-9]+\\(" in "filterMapSum$",
  c "___hpl__fuse__[0-9]+" in "toListSum$",
  noc "l_List_(mapTR|filterTR)_loop[A-Za-z0-9_]*spec__[0-9]+\\(|appendList|l_Array_toList|foldlMUnsafe_fold[A-Za-z0-9_]*spec__[0-9]+\\(" in "toListSum$",
  c "___hpl__fuse__[0-9]+" in "big$",
  noc "l_List_(mapTR|filterTR)_loop[A-Za-z0-9_]*spec__[0-9]+\\(|appendList|l_Array_toList|foldlMUnsafe_fold[A-Za-z0-9_]*spec__[0-9]+\\(" in "big$",
  c "___hpl__fuse__[0-9]+" in "panicky$",
  noc "l_List_(mapTR|filterTR)_loop[A-Za-z0-9_]*spec__[0-9]+\\(|appendList|l_Array_toList|foldlMUnsafe_fold[A-Za-z0-9_]*spec__[0-9]+\\(" in "panicky$",
  c "___hpl__fuse__[0-9]+" in "flatMapTR\\.go\\._at_\\.extend\\.spec_[0-9]*(\\._hpl)?$",
  noc "l_List_(mapTR|filterTR)_loop[A-Za-z0-9_]*spec__[0-9]+\\(|appendList|l_Array_toList|foldlMUnsafe_fold[A-Za-z0-9_]*spec__[0-9]+\\(" in "flatMapTR\\.go\\._at_\\.extend\\.spec_[0-9]*(\\._hpl)?$",
  c "___hpl__fuse__[0-9]+" in "flatMapTR\\.go\\._at_\\.flatSum\\.spec_[0-9]*(\\._hpl)?$",
  noc "l_List_(mapTR|filterTR)_loop[A-Za-z0-9_]*spec__[0-9]+\\(|appendList|l_Array_toList|foldlMUnsafe_fold[A-Za-z0-9_]*spec__[0-9]+\\(" in "flatMapTR\\.go\\._at_\\.flatSum\\.spec_[0-9]*(\\._hpl)?$",
  c "l_List_range" in "rangeTwice(\\._hpl)?$",
  noc "___hpl__(fuse|pull)__" in "rangeTwice(\\._hpl)?$",
  c "___hpl__pull__[0-9]+(___hpl__trmc|___hpl__lb__[0-9]+___hpl__entry)?___hpl_in" in "zipTwice(\\._hpl)?$",
  c "l_List_foldl___at___00zipTwice_spec__0\\(" in "zipTwice(\\._hpl)?$",
  noc "l_List_range|___hpl__fuse__" in "zipTwice(\\._hpl)?$",
  noc "List_reverse" in "List\\.range\\.loop\\._hpl_lib\\._hpl_fwd\\._hpl_fuse_[0-9]*\\._hpl_fuse_[0-9]*(\\._hpl_[a-z]*(_[0-9]+)?)*$",
  noc "List_reverse" in "mapFilter\\.spec_1\\._hpl_fuse_[0-9]*\\._hpl_fuse_[0-9]*(\\._hpl_[a-z]*)*$",
  c "___hpl__fuse__[0-9]+" in "callStep$",
  noc "l_List_mapTR_loop[A-Za-z0-9_]*spec__[0-9]+\\(|l_List_reverse" in "callStep$",
  c "___hpl__fuse__[0-9]+" in "exits$",
  noc "l_List_mapTR_loop[A-Za-z0-9_]*spec__[0-9]+\\(|l_List_reverse" in "exits$",
  c "___hpl__fuse__[0-9]+" in "anyOver$",
  noc "l_List_mapTR_loop[A-Za-z0-9_]*spec__[0-9]+\\(|l_List_reverse" in "anyOver$",
  c "___hpl__fuse__[0-9]+" in "findOver$",
  noc "l_List_mapTR_loop[A-Za-z0-9_]*spec__[0-9]+\\(|l_List_reverse" in "findOver$",
  c "___hpl__fuse__[0-9]+" in "panicFold$",
  noc "l_List_mapTR_loop[A-Za-z0-9_]*spec__[0-9]+\\(|l_List_reverse" in "panicFold$",
  c "___hpl__fuse__[0-9]+" in "exitsCall$",
  noc "l_List_mapTR_loop[A-Za-z0-9_]*spec__[0-9]+\\(|l_List_reverse" in "exitsCall$",
  noc "___hpl__fuse__[0-9]+" in "usedTwice(\\._hpl)?$",
  c "l_List_mapTR_loop|l_List_reverse|hpl_lb_snoc\\(|hpl_lbf?_link\\(" in "usedTwice(\\._hpl)?$",
  noc "___hpl__fuse__[0-9]+" in "bothPanic$",
  c "^(x_[0-9]+) = .*List_mapTR_loop[A-Za-z0-9_]*\\(x_" "…" "List_foldl[A-Za-z0-9_]*\\(x_[0-9]+, x_[0-9]+, \\1\\)" in "^bothPanic$",
  noc "___hpl__fuse__[0-9]+" in "exitsPanic$",
  c "l_List_mapTR_loop|l_List_reverse|hpl_lb_snoc\\(|hpl_lbf?_link\\(" in "exitsPanic$",
  noc "___hpl__fuse__[0-9]+" in "exitsPartial$",
  c "l_List_mapTR_loop|l_List_reverse|hpl_lb_snoc\\(|hpl_lbf?_link\\(" in "exitsPartial$",
  noc "___hpl__fuse__[0-9]+" in "callPartial$",
  c "l_List_mapTR_loop|l_List_reverse|hpl_lb_snoc\\(|hpl_lbf?_link\\(" in "callPartial$",
  herr "^fuse\\tusedTwice\\t.*\\tkept\\tthe list is used otherwise" under "--explain",
  herr "^fuse\\tcallPartial\\t.*\\tkept\\tthe consumer calls spin, which may panic or not terminate, and so may the producer" under "--explain",
  herr "^fuse\\tbothPanic\\t.*\\tkept\\tthe consumer calls pick, which may panic or not terminate, and so may the producer" under "--explain",
  herr "^fuse\\texitsPanic\\t.*\\tkept\\tthe consumer's step returns \\(early exit\\) and the producer may panic or not terminate" under "--explain",
  herr "^fuse\\texitsPartial\\t.*\\tkept\\tthe consumer's step returns \\(early exit\\) and the producer may panic or not terminate" under "--explain",
  c "hpl_lb_new\\(\\)" in "rangeFilter$",
  c "___hpl__lb__[0-9]+" in "rangeFilter$",
  noc "List_reverse|lean_array_to_list|l_Array_toList" in "rangeFilter$",
  c "hpl_lb_new\\(\\)" in "mapFilter$",
  c "___hpl__lb__[0-9]+" in "mapFilter$",
  noc "List_reverse|lean_array_to_list|l_Array_toList" in "mapFilter$",
  c "hpl_lb_new\\(\\)" in "flatSum$",
  c "___hpl__lb__[0-9]+" in "flatSum$",
  noc "List_reverse|lean_array_to_list|l_Array_toList" in "flatSum$",
  c "hpl_lb_new\\(\\)" in "extend$",
  c "___hpl__lb__[0-9]+" in "extend$",
  noc "List_reverse|lean_array_to_list|l_Array_toList" in "extend$",
  c "hpl_lb_new\\(\\)" in "collect$",
  c "___hpl__lb__[0-9]+" in "collect$",
  noc "List_reverse|lean_array_to_list|l_Array_toList" in "collect$",
  c "hpl_lb_new\\(\\)" in "arrToList$",
  c "___hpl__lb__[0-9]+" in "arrToList$",
  noc "List_reverse" in "arrToList$",
  c "hpl_lb_new\\(\\)" in "panickyList$",
  c "___hpl__lb__[0-9]+" in "panickyList$",
  noc "List_reverse|lean_array_to_list|l_Array_toList" in "panickyList$",
  c "hpl_lb_new\\(\\)" in "usedTwice(\\._hpl)?$",
  c "___hpl__lb__[0-9]+" in "usedTwice(\\._hpl)?$",
  noc "List_reverse|lean_array_to_list|l_Array_toList" in "usedTwice(\\._hpl)?$",
  c "hpl_lb_new\\(\\)" in "^u64s(\\._hpl)?$",
  c "___hpl__lb__[0-9]+" in "^u64s(\\._hpl)?$",
  noc "List_reverse|lean_array_to_list|l_Array_toList" in "^u64s(\\._hpl)?$",
  c "hpl_lb_new\\(\\)" in "^ptStep(\\._hpl)?$",
  c "___hpl__lb__[0-9]+" in "^ptStep(\\._hpl)?$",
  noc "List_reverse|lean_array_to_list|l_Array_toList" in "^ptStep(\\._hpl)?$",
  c "hpl_lb_new\\(\\)" in "ptRun$",
  c "___hpl__lb__[0-9]+" in "ptRun$",
  noc "List_reverse|lean_array_to_list|l_Array_toList" in "ptRun$",
  c "hpl_lb_snoc\\(" in "\\._hpl_lb_[0-9]*(\\._hpl_[a-z]*)*$",
  c "hpl_lb_done\\(" in "\\._hpl_lb_[0-9]*(\\._hpl_[a-z]*)*$",
  noc "List_reverse|lean_array_to_list|l_Array_toList|lean_array_push|appendList" in "\\._hpl_lb_[0-9]*(\\._hpl_[a-z]*)*$",
  noc "hpl_lb_" in "peek$",
  herr "^fuse\\tpeek\\t.*\\t_hpl_lb\\tkept\\t" under "--explain",
  noc "hpl_lb_[a-z]*\\(x_|hpl_lb_new\\(\\)" under "-Z disable=lb,trmc",
  c "hpl_lbf?_link\\(" in "\\.u64s\\.spec_[0-9]*(\\._hpl_[a-z]*)*\\._hpl_lb_[0-9]*(\\._hpl_[a-z]*)*$",
  c "hpl_lbf?_fin\\(" in "\\.u64s\\.spec_[0-9]*(\\._hpl_[a-z]*)*\\._hpl_lb_[0-9]*(\\._hpl_[a-z]*)*$",
  noc "hpl_lb_snoc|List_reverse" in "\\.u64s\\.spec_[0-9]*(\\._hpl_[a-z]*)*\\._hpl_lb_[0-9]*(\\._hpl_[a-z]*)*$",
  c "hpl_lbf?_link\\(" in "\\.ptStep\\.spec_[0-9]*(\\._hpl_[a-z]*)*\\._hpl_lb_[0-9]*(\\._hpl_[a-z]*)*$",
  c "hpl_lbf?_fin\\(" in "\\.ptStep\\.spec_[0-9]*(\\._hpl_[a-z]*)*\\._hpl_lb_[0-9]*(\\._hpl_[a-z]*)*$",
  noc "hpl_lb_snoc|List_reverse" in "\\.ptStep\\.spec_[0-9]*(\\._hpl_[a-z]*)*\\._hpl_lb_[0-9]*(\\._hpl_[a-z]*)*$",
  herr "^fuse\\t.*\\t_hpl_lb\\tkept\\tthe list has hpl's layout" under "--explain" × 0,
  c "lean_is_exclusive\\(" in "\\.mapFresh\\.spec_[0-9]*\\._hpl_lb_[0-9]*(\\._hpl_fast|\\._hpl_slow)?$",
  c "hpl_lbf?_link\\(" in "\\.mapFresh\\.spec_[0-9]*\\._hpl_lb_[0-9]*(\\._hpl_fast|\\._hpl_slow)?$",
  c "hpl_lbf?_link\\(" in "\\.mapFresh\\.spec_[0-9]*\\._hpl_lb_[0-9]*\\._hpl_shared(\\._hpl_[a-z]*)*$",
  noc "lean_is_exclusive|(lean|hpl)_dec_ref\\(|lean_inc\\(" in "\\.mapFresh\\.spec_[0-9]*\\._hpl_lb_[0-9]*\\._hpl_shared(\\._hpl_[a-z]*)*$",
  c "lean_is_exclusive\\(" in "\\.lensFresh\\.spec_[0-9]*\\._hpl_lb_[0-9]*(\\._hpl_fast|\\._hpl_slow)?$",
  c "hpl_lbf?_link\\(" in "\\.lensFresh\\.spec_[0-9]*\\._hpl_lb_[0-9]*(\\._hpl_fast|\\._hpl_slow)?$",
  c "hpl_lbf?_link\\(" in "\\.lensFresh\\.spec_[0-9]*\\._hpl_lb_[0-9]*\\._hpl_shared(\\._hpl_[a-z]*)*$",
  noc "lean_is_exclusive|(lean|hpl)_dec_ref\\(|lean_inc\\(" in "\\.lensFresh\\.spec_[0-9]*\\._hpl_lb_[0-9]*\\._hpl_shared(\\._hpl_[a-z]*)*$",
  c "lean_is_exclusive\\(" in "\\.mapMixed\\.spec_[0-9]*\\._hpl_lb_[0-9]*(\\._hpl_fast|\\._hpl_slow)?$",
  c "hpl_lbf?_link\\(" in "\\.mapMixed\\.spec_[0-9]*\\._hpl_lb_[0-9]*(\\._hpl_fast|\\._hpl_slow)?$",
  c "hpl_lbf?_link\\(" in "\\.mapMixed\\.spec_[0-9]*\\._hpl_lb_[0-9]*\\._hpl_shared(\\._hpl_[a-z]*)*$",
  noc "lean_is_exclusive|(lean|hpl)_dec_ref\\(|lean_inc\\(" in "\\.mapMixed\\.spec_[0-9]*\\._hpl_lb_[0-9]*\\._hpl_shared(\\._hpl_[a-z]*)*$",
  c "lean_is_exclusive\\(" in "\\.usedTwice\\.spec_[0-9]*\\._hpl_lb_[0-9]*\\._hpl_entry$",
  c "___hpl__shared[_a-z]*\\(" in "\\.usedTwice\\.spec_[0-9]*\\._hpl_lb_[0-9]*\\._hpl_entry$",
  c "lean_is_exclusive\\(" in "\\.usedTwice\\.spec_[0-9]*\\._hpl_lb_[0-9]*(\\._hpl_fast|\\._hpl_slow)?$",
  c "hpl_lbf?_link\\(" in "\\.usedTwice\\.spec_[0-9]*\\._hpl_lb_[0-9]*(\\._hpl_fast|\\._hpl_slow)?$",
  c "hpl_lbf?_link\\(" in "\\.usedTwice\\.spec_[0-9]*\\._hpl_lb_[0-9]*\\._hpl_shared(\\._hpl_[a-z]*)*$",
  noc "lean_is_exclusive|(lean|hpl)_dec_ref\\(|lean_inc\\(" in "\\.usedTwice\\.spec_[0-9]*\\._hpl_lb_[0-9]*\\._hpl_shared(\\._hpl_[a-z]*)*$",
  c "hpl_string_of_array\\(x_0\\)" in "^strOf$",
  noc "lean_array_to_list|Array_toList|lean_string_mk|HplRt_String_mk|hpl_lb_|hpl_a[0-9]+_(un)?box|hpl_l_strOf\\(" in "^strOf$",
  c "hpl_string_of_array\\(" in "strOfFilter\\._hpl$",
  noc "lean_array_to_list|Array_toList|lean_string_mk|HplRt_String_mk|hpl_lb_" in "strOfFilter\\._hpl$",
  c "^(x_[0-9]+) = .*Array_toListImpl[A-Za-z0-9_]*\\(x_" "…" "HplRt_String_mk[A-Za-z0-9_]*\\(\\1\\)" "…" "List_lengthTRAux[A-Za-z0-9_]*\\(\\1," in "^strKeep\\._hpl$",
  noc "hpl_string_of_array\\(" in "^strKeep\\._hpl$",
  noc "hpl_string_of_array\\(x_" under "-Z disable=strarr",
  oracle "^oracle\\tsummary\\t.*\\tcases=120\\t.*\\tfailures=0\\t.*\\tout_of_fuel=[1-9]" under "--only rangeSum --only rangeFilter --only callStep --only extend -T cases=30",
  oracle "^oracle\\tsummary\\t.*\\tcases=90\\t.*\\tfailures=0\\t" under "--only strOf --only strOfFilter --only strKeep -T cases=30",
  oracle "^oracle\\tsummary\\t.*\\tlb_fns=[1-9][0-9]*\\tlb_refused=0\\t" under "-T no-roots",
  oracle "^oracle\\tlb\\t" under "-T no-roots" × 0,
  variant "-Z" "disable=native,namerules",
  noc "hpl_(slice_is_nat|slice_to_nat|split_on_aux|float_of_nat|ba_push|fa_push|fa_fill|string_of_array|arr_extract|arr_reverse|arr_append|arr_cat|arr_revpre|arr_rotl)\\((x_|NULL)|___hpl__(rep|cnte?)__" under "-Z disable=native,namerules"]
def main (args : List String) : IO UInt32 := do
  let z := args.length
  IO.println s!"{rangeSum (100 + z)} {rangeSum 0} {rangeFilter [1, 3, 5] (8 + z)} {rangeFilter [] 0} {rangeTwice (9 + z)}"
  IO.println s!"{zipIdxSum [5, 2, 9, 4 + z]} {zipIdxSum []} {zipOther [5, 2, 9] (2 + z)} {zipOther [5, 2, 9] 7} {zipOther [] 3} {zipTwice [4, 8, 15, 16]}"
  let xs := [3, 1, 4, 1, 5, 9, 2, 6, 5, 3 + z]
  IO.println s!"{mapFilter xs 1} {mapFilter [] 0} {filterMapSum xs 2} {filterMapSum [] 0} {flatSum [xs, [], [2, 4], xs] 0} {flatSum [] 1}"
  IO.println s!"{toListSum xs.toArray 0} {toListSum #[] 1} {big xs} {panicky [0, 2, 9, 1 + z, 7] #[10, 20, 30]}"
  IO.println s!"{usedTwice xs 2} {callStep xs 1} {exits xs 2} {exits xs 0}"
  IO.println s!"{collect xs 1} {collect xs 0} {collect [] 0} {arrToList xs.toArray 1} {arrToList #[] 0} {u64s [1, 2, 18446744073709551615] (7 + z.toUInt64)} {u64s [] 1}"
  let ps := [{ x := 4, y := 5 }, { x := 4294967295, y := z.toUInt32 }]
  IO.println s!"{(ptStep ps 2).map (·.x)} {ps.map (·.x)} {(ptStep [] 1).length} {ptRun (1000 + z) 7}"
  IO.println s!"{panickyList [0, 2, 9, 1 + z, 7] #[10, 20, 30]} {sharedAfter xs 1} {sharedAfter [] 0} {peek xs} {(mapFilter (List.range (3000 + z)) 2).length}"
  let cs := #['a', 'é', '→', '𝔸', Char.ofNat z, 'b', Char.ofNat 127, Char.ofNat 128, Char.ofNat 2047, Char.ofNat 2048, Char.ofNat 65535, Char.ofNat 65536, Char.ofNat 1114111]
  IO.println s!"{strOf cs} {(strOf cs).utf8ByteSize} {(strOf cs).length} [{strOf #[]}] {strOf cs == String.ofList cs.toList} {strOfFilter cs 'b'} {strKeep cs} {(strOf (cs.push 'z')).push 'y'}"
  let raw := #['a', rawChar (0xD800 + z.toUInt32), rawChar 0xDFFF, rawChar 0x110000, rawChar 0x1FFFFF, rawChar (0x200000 + z.toUInt32), rawChar 0x80000000, rawChar 0xFFFFFFFF, 'b']
  IO.println s!"{(strOf raw).toUTF8.toList} {(strOfFilter raw 'b').toUTF8.toList} {(strOf raw).length} {(strOf raw).utf8ByteSize}"
  let t := #[10, 20, 30, 5 + z]
  IO.println s!"{anyOver xs 3} {anyOver xs 5} {anyOver [] 1} {findOver xs 1} {findOver xs 5} {panicFold [0, 2, 9, 1 + z, 7] t}"
  IO.println s!"{bothPanic [0, 2, 9, 1 + z, 7] t} {exitsPanic [0, 7, 1, 9, 2 + z, 8] t} {exitsPanic [0, 9] t} {exitsPartial xs} {exitsPartial [1, 9]} {exitsCall xs} {exitsCall [1, 9]} {callPartial [3, 1, 8 + z] t} {arrPanicFold #[0, 2, 9, 1 + z, 7] t} {arrPanicFold #[] t}"
  let ws := ["b", "a", "ab", "c" ++ toString z, "c", "ba"]
  IO.println s!"{mapFresh xs.toArray 1} {mapFresh #[] 0} {lensFresh (ws ++ ws).toArray} {lensFresh #[]} {mapShared xs 2} {mapShared [] 0} {mapMixed xs (3 + z)} {mapMixed [] 1} {xs}"
  IO.println s!"{zipNext xs} {zipNext []} {zipNext [1]} {zipTwo xs [7, 8 + z]} {zipTwo [2, 9] xs} {zipTwo [] xs} {zipStr ws} {zipStr (ws ++ ws)} {zipStr []} {filterLen xs 1} {filterLen [] 0} {mapLen ws} {ws}"
  for n in [0, 1, 4, 6, 8] do
    let sols := queens (n + z)
    let cs := sols.foldl (fun h qs => (h * 31 + qs.foldl (fun g q => (g * 7 + q) % P) 0) % P) 0
    IO.println s!"{n} {cs} {sols.length} {safe [1, 3] 0} {safe [1, 3] 4}"
  return 0
