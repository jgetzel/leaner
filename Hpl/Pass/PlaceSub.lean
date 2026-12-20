module

public import Hpl.Spec.Place
import Hpl.Pass.Place

public section

set_option autoImplicit false

namespace Hpl.Place

def subB (G : Types) (sc : Bool) : Nat → List (LTy × LTy) → LTy → LTy → Bool
  | 0, _, a, b => b == .any || a == b || a == .never || (sc && a == .scalar && b != .never)
  | n + 1, A, a, b =>
    b == .any || a == b || a == .never || (sc && a == .scalar && b != .never) ||
      (match a, b with
       | .array e, .array e' => subB G sc n A e e'
       | .fn ps r, .fn qs s =>
         b == .closure || (ps.length == qs.length && subB G sc n A r s && (qs.zip ps).all fun p => subB G sc n A p.1 p.2)
       | .data .., .data .. =>
         A.contains (a, b) ||
           ((G.ctors a).length == (G.ctors b).length &&
             ((G.ctors a).zip (G.ctors b)).all fun p =>
               p.1.length == p.2.length && (p.1.zip p.2).all fun q => q.1.lean == q.2.lean && subB G sc n ((a, b) :: A) q.1.ty q.2.ty)
       | .scalar, _ | .leaf, _ | .var .., _ | .lam .., _ | .any, _ | .never, _
       | .array _, .scalar | .array _, .leaf | .array _, .var .. | .array _, .data .. | .array _, .fn .. | .array _, .lam .. | .array _, .any | .array _, .never
       | .fn .., .scalar | .fn .., .leaf | .fn .., .var .. | .fn .., .data .. | .fn .., .array _ | .fn .., .lam .. | .fn .., .any | .fn .., .never
       | .data .., .scalar | .data .., .leaf | .data .., .var .. | .data .., .array _ | .data .., .fn .. | .data .., .lam .. | .data .., .any | .data .., .never => false)

def Types.le (G : Types) (a b : LTy) : Bool := subB G true (2 * G.insts.length + 8) [] a b

def Types.leStrict (G : Types) (a b : LTy) : Bool := subB G false (2 * G.insts.length + 8) [] a b

def Types.mayBeScalar (G : Types) (t : LTy) : Bool :=
  let cs := G.ctors t
  cs.isEmpty || cs.any (·.isEmpty) || cs.length == 1 && cs.all (·.length ≤ 1)

def Types.disjointN (G : Types) : Nat → LTy → LTy → Bool
  | 0, _, _ => false
  | n + 1, a, b =>
    match a, b with
    | .scalar, .data .. => !G.mayBeScalar b
    | .data .., .scalar => !G.mayBeScalar a
    | .scalar, .array _ | .array _, .scalar
    | .leaf, .data .. | .data .., .leaf | .leaf, .array _ | .array _, .leaf | .leaf, .fn .. | .fn .., .leaf
    | .array _, .data .. | .data .., .array _ | .array _, .fn .. | .fn .., .array _ | .data .., .fn .. | .fn .., .data .. => true
    | .array e, .array e' => G.disjointN n e e'
    | .data c as, .data c' bs => c == c' && as.length == bs.length && (as.zip bs).any fun p => G.disjointN n p.1 p.2
    | .scalar, _ | .leaf, _ | .var .., _ | .fn .., _ | .lam .., _ | .any, _ | .never, _ | .array _, _ | .data .., _ => false

def Types.disjoint (G : Types) (a b : LTy) : Bool := G.disjointN tyFuel a b

def Types.widen (G : Types) (a : LTy) (ok : LTy → Bool) : LTy :=
  if ok a then a else
    let cands := G.insts.filter fun d => G.le a d && ok d
    (cands.find? fun d => cands.all (G.le d ·)).getD .any

def Types.lub (G : Types) : LTy → LTy → LTy
  | .array e, .array e' => .array (G.lub e e')
  | a, b => if G.le a b then b else if G.le b a then a else G.widen a (G.le b ·)

private def unshift (c : Nat) : Nat → Nat → LTy → Option LTy
  | 0, _, _ => none
  | n + 1, d, t =>
    match t with
    | .var i as => if i < d then (as.mapM (unshift c n d)).map (.var i ·) else if i < d + c then none else (as.mapM (unshift c n d)).map (.var (i - c) ·)
    | .data m as => (as.mapM (unshift c n d)).map (.data m ·)
    | .array e => (unshift c n d e).map .array
    | .fn ps r => (ps.mapM (unshift c n d)).bind fun ps' => (unshift c n d r).map (.fn ps' ·)
    | .lam k b => (unshift c n (d + k) b).map (.lam k ·)
    | .scalar => some .scalar
    | .leaf => some .leaf
    | .any => some .any
    | .never => some .never

private def varsIn : Nat → Nat → LTy → List Nat
  | 0, _, _ => []
  | n + 1, c, t =>
    match t with
    | .var i as => (if i ≥ c then [i - c] else []) ++ as.flatMap (varsIn n c)
    | .data _ as => as.flatMap (varsIn n c)
    | .array e => varsIn n c e
    | .fn ps r => ps.flatMap (varsIn n c) ++ varsIn n c r
    | .lam k b => varsIn n (c + k) b
    | .scalar | .leaf | .any | .never => []

private def unknown (c : Nat) (p : LTy) : List (Nat × LTy) := (varsIn tyFuel c p).map (·, .any)

private def lowerBounds (unk : Bool) : Nat → Bool → Nat → LTy → LTy → List (Nat × LTy)
  | 0, _, c, p, _ => if unk then unknown c p else []
  | n + 1, pos, c, p, a =>
    match p, a with
    | .var i [], a =>
      if pos && i ≥ c then
        match unshift c tyFuel 0 a with
        | some t => [(i - c, t)]
        | none => if unk then [(i - c, .any)] else []
      else []
    | .data m ps, .data m' as =>
      if m == m' && ps.length == as.length then (ps.zip as).flatMap fun q => lowerBounds unk n pos c q.1 q.2 else if unk then unknown c p else []
    | .array p, .array a => lowerBounds unk n pos c p a
    | .lam k p, .lam k' a => if k == k' then lowerBounds unk n pos (c + k) p a else if unk then unknown c p else []
    | .fn ps r, .fn as b =>
      if ps.length == as.length then ((ps.zip as).flatMap fun q => lowerBounds unk n (!pos) c q.1 q.2) ++ lowerBounds unk n pos c r b
      else if unk then unknown c p else []
    | _, .never | _, .scalar | _, .leaf => []
    | p, _ => if unk then unknown c p else []

private def mentions (i : Nat) : Nat → Nat → LTy → Bool
  | 0, _, _ => true
  | n + 1, c, t =>
    match t with
    | .var j as => j == i + c || as.any (mentions i n c)
    | .data _ as => as.any (mentions i n c)
    | .array e => mentions i n c e
    | .fn ps r => ps.any (mentions i n c) || mentions i n c r
    | .lam k b => mentions i n (c + k) b
    | .scalar | .leaf | .any | .never => false

def Types.fixed (G : Types) (kinds : List Nat) (ps : List LTy) (as : List (Option LTy)) : List LTy :=
  let bs := (ps.zip as).flatMap fun q =>
    match q.2 with
    | some a => lowerBounds true tyFuel true 0 q.1 a
    | none => unknown 0 q.1
  kinds.zipIdx.map fun k =>
    if k.1 != 0 then .var k.2 [] else
      match (bs.filter (·.1 == k.2)).map (·.2) with
      | [] => .var k.2 []
      | b :: rest =>
        let t := rest.foldl G.lub b
        if t == .never then .var k.2 [] else t

def LTy.hasAny : Nat → LTy → Bool
  | 0, _ => true
  | n + 1, t =>
    match t with
    | .any => true
    | .var _ as | .data _ as => as.any (LTy.hasAny n)
    | .array e => LTy.hasAny n e
    | .fn ps r => ps.any (LTy.hasAny n) || LTy.hasAny n r
    | .lam _ b => LTy.hasAny n b
    | .scalar | .leaf | .never => false

def hides (ps : List LTy) (as : List (Option LTy)) (r : LTy) : Bool :=
  LTy.hasAny tyFuel r || ps.zipIdx.any fun p =>
    LTy.hasAny tyFuel p.1 && match as[p.2]? with
      | some (some .scalar) | some (some .leaf) | some (some .never) => false
      | _ => true

def Types.targs (G : Types) (ext : Bool) (kinds : List Nat) (ps : List LTy) (r : LTy) (as : List (Option LTy)) (tx : LTy) : List LTy :=
  let bs := (ps.zip as).flatMap fun q =>
    match q.2 with
    | some a => lowerBounds true tyFuel true 0 q.1 a
    | none => unknown 0 q.1
  let rs := lowerBounds false tyFuel false 0 r tx
  let us := lowerBounds true tyFuel true 0 r tx
  kinds.zipIdx.map fun k =>
    if ps.any (mentions k.2 tyFuel 0) then
      if k.1 == 0 then ((bs ++ rs).filter (·.1 == k.2)).foldl (fun t b => G.lub t b.2) .never else .any
    else if ext && hides ps as r then .any
    else if k.1 == 0 then
      match (us.filter (·.1 == k.2)).map (·.2) with
      | u :: rest => rest.foldl (fun t b => if G.le t b then t else if G.le b t then b else .any) u
      | [] => (rs.filter (·.1 == k.2)).foldl (fun t b => G.lub t b.2) .never
    else .lam k.1 .never

end Hpl.Place
