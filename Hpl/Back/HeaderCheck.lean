module

import Hpl.Back.EmitC.Names
import Hpl.Back.EmitC.CType
import Hpl.Back.EmitC.Interop
import Hpl.Front.LeanWf
import Gear.Dedup
public import Hpl.Front.IR.Ext
open Gear (dedup)

public section

namespace Hpl.HeaderCheck
open Hpl.EmitC

structure Decl where
  name : String
  pos : String
  sym : String
  args : List CArg
  noLen : List Nat
  ret : CRet
  lean : List (String × Bool)
  rlean : String
  rptr : Bool

private inductive Want where
  | int (size : Nat) (signed : Option Bool)
  | bool
  | float (size : Nat)
  | cptr
  | ptrTo (w : Want)
  | fnptr
  | struct (size align : Nat) (fields : List (String × Nat × Want))
  | void
  | ignored
  deriving Inhabited

private def Want.text : Want → String
  | .int s none => s!"a {s}-byte integer"
  | .int s (some g) => s!"{if g then "a signed" else "an unsigned"} {s}-byte integer"
  | .bool => "bool"
  | .float 4 => "float"
  | .float _ => "double"
  | .cptr => "a pointer (any type) or size_t"
  | .ptrTo w => s!"a pointer to void or to {w.text}"
  | .fnptr => "a function pointer"
  | .struct s a fs => s!"a structure of {s} bytes, alignment {a}" ++ (if fs.isEmpty then "" else
      s!", whose members of these names, where it has them, are {", ".intercalate (fs.attach.map fun ⟨(n, o, w), _⟩ => s!"{n} at {o}: {w.text}")}")
  | .void => "void"
  | .ignored => "void, or a scalar or pointer result hpl ignores"

private def cxxKeywords : List String := ["alignas","alignof","and","and_eq","asm","bitand","bitor","catch","char8_t","char16_t","char32_t","class",
  "compl","concept","consteval","constexpr","constinit","const_cast","co_await","co_return","co_yield","decltype","delete","dynamic_cast",
  "explicit","export","friend","mutable","namespace","new","noexcept","not","not_eq","nullptr","operator","or","or_eq","private",
  "protected","public","reinterpret_cast","requires","static_assert","static_cast","template","this","thread_local","throw","try",
  "typeid","typename","using","virtual","wchar_t","xor","xor_eq"]

private partial def wantOf (lay : Gear.Layout.Data) (t : Ty) (sg : Bool) : Want :=
  match t.cAbi?, t.placedOn? lay {} with
  | some a, some (_, _, p) => .struct p.size p.align (((t.cMembers a).zip p.offsets).filterMap fun ((n, ft, fsg), o) =>
      if cxxKeywords.contains n then none else some (n, o, wantOf lay ft fsg))
  | some _, none => .void
  | none, _ => match t with
    | .bool => .bool
    | .f32 => .float 4
    | .f64 => .float 8
    | .u8 => .int 1 (some sg) | .u16 => .int 2 (some sg) | .u32 => .int 4 (some sg) | .u64 => .int 8 (some sg)
    | .usize => .int lay.word (some false)
    | .obj | .int | .struct .. | .arr _ | .adt _ | .sum _ | .u128 => .void

private def Want.expr (w : Want) (T : String) : String :=
  match w with
  | .int s g => s!"hpl_chk::i<{T}>({s}, {match g with | none => "-1" | some true => "1" | some false => "0"})"
  | .bool => s!"hpl_chk::b<{T}>()"
  | .float s => s!"hpl_chk::fl<{T}>({s})"
  | .cptr => s!"hpl_chk::ptr<{T}>()"
  | .ptrTo w => s!"(hpl_chk::k<{T}>::v == 4 && (hpl_chk::k<hpl_chk::pt<{T}>>::v == 0 || {w.expr s!"hpl_chk::pt<{T}>"}))"
  | .fnptr => s!"hpl_chk::fp<{T}>()"
  | .struct s a fs => s!"(hpl_chk::st<{T}>({s}, {a})" ++ String.join (fs.attach.map fun ⟨(n, o, fw), _⟩ =>
      s!" && (!hpl_chk::m_{n}<{T}>::has || (hpl_chk::m_{n}<{T}>::off() == {o} && {fw.expr s!"typename hpl_chk::m_{n}<{T}>::t"}))") ++ ")"
  | .void => s!"(hpl_chk::k<{T}>::v == 0)"
  | .ignored => s!"(hpl_chk::k<{T}>::v != 5)"

private def Want.fields : Want → List String
  | .struct _ _ fs => fs.attach.foldl (fun acc ⟨(n, _, w), _⟩ => acc ++ [n] ++ w.fields) []
  | .ptrTo w => w.fields
  | _ => []

private def prelude : String := "namespace hpl_chk {
struct none {};
template<int I, class... A> struct at { typedef none t; };
template<class H, class... A> struct at<0, H, A...> { typedef H t; };
template<int I, class H, class... A> struct at<I, H, A...> { typedef typename at<I - 1, A...>::t t; };
template<class F> struct fn { static constexpr int n = -1; static constexpr bool var = false; typedef none r; template<int I> using p = none; };
template<class R, class... A> struct fn<R(A...)> { static constexpr int n = sizeof...(A); static constexpr bool var = false; typedef R r; template<int I> using p = typename at<I, A...>::t; };
template<class R, class... A> struct fn<R(A...) noexcept> : fn<R(A...)> {};
template<class R, class... A> struct fn<R(A..., ...)> : fn<R(A...)> { static constexpr bool var = true; };
template<class R, class... A> struct fn<R(A..., ...) noexcept> : fn<R(A..., ...)> {};
template<class T> struct isfn { static constexpr bool v = false; };
template<class R, class... A> struct isfn<R(A...)> { static constexpr bool v = true; };
template<class R, class... A> struct isfn<R(A...) noexcept> { static constexpr bool v = true; };
template<class R, class... A> struct isfn<R(A..., ...)> { static constexpr bool v = true; };
template<class R, class... A> struct isfn<R(A..., ...) noexcept> { static constexpr bool v = true; };
template<class T> struct unc { typedef T t; };
template<class T> struct unc<const T> { typedef T t; };
template<class T> struct unc<volatile T> { typedef T t; };
template<class T> struct unc<const volatile T> { typedef T t; };
template<class T> struct pt_ { typedef none t; };
template<class T> struct pt_<T*> { typedef typename unc<T>::t t; };
template<class T> using pt = typename pt_<typename unc<T>::t>::t;
template<class T> struct k_ { static constexpr int v = __is_enum(T) ? 1 : (__is_class(T) || __is_union(T)) ? 5 : 6; };
template<class T> struct k_<T*> { static constexpr int v = 4; };
template<> struct k_<void> { static constexpr int v = 0; };
template<> struct k_<bool> { static constexpr int v = 2; };
#define HPL_INT(T) template<> struct k_<T> { static constexpr int v = 1; };
HPL_INT(char) HPL_INT(signed char) HPL_INT(unsigned char) HPL_INT(short) HPL_INT(unsigned short) HPL_INT(int) HPL_INT(unsigned) HPL_INT(long) HPL_INT(unsigned long) HPL_INT(long long) HPL_INT(unsigned long long) HPL_INT(wchar_t) HPL_INT(char16_t) HPL_INT(char32_t)
#undef HPL_INT
template<> struct k_<float> { static constexpr int v = 3; };
template<> struct k_<double> { static constexpr int v = 3; };
template<> struct k_<long double> { static constexpr int v = 3; };
template<class T> struct k { static constexpr int v = k_<typename unc<T>::t>::v; };
template<class T, class = void> struct complete { static constexpr bool v = false; };
template<class T> struct complete<T, decltype(void(sizeof(T)))> { static constexpr bool v = true; };
template<class T> constexpr int sz() { if constexpr (k<T>::v == 0 || k<T>::v == 6 || isfn<T>::v) return 0; else if constexpr (!complete<T>::v) return 0; else return (int)sizeof(T); }
template<class T> constexpr int al() { if constexpr (k<T>::v == 0 || k<T>::v == 6 || isfn<T>::v) return 0; else if constexpr (!complete<T>::v) return 0; else return (int)alignof(T); }
template<class T, bool E = __is_enum(T)> struct sg { static constexpr int v = T(-1) < T(0) ? 1 : 0; };
template<class T> struct sg<T, true> { static constexpr int v = -1; };
template<> struct sg<char, false> { static constexpr int v = -1; };
template<class T> constexpr int sgn() { if constexpr (k<T>::v == 1) return sg<typename unc<T>::t>::v; else return 0; }
template<class T> constexpr bool i(int s, int g) { return k<T>::v == 1 && sz<T>() == s && (g < 0 || sgn<T>() < 0 || sgn<T>() == g); }
template<class T> constexpr bool ptr() { return k<T>::v == 4 || i<T>((int)sizeof(void*), 0); }
template<class T> constexpr bool fp() { return k<T>::v == 4 && isfn<pt<T>>::v; }
template<class T> constexpr bool st(int s, int a) { return k<T>::v == 5 && sz<T>() == s && al<T>() == a; }
template<class T> constexpr bool fl(int s) { return k<T>::v == 3 && sz<T>() == s; }
template<class T> constexpr bool b() { return k<T>::v == 2; }
template<int N, class T, bool ok> struct show { static_assert(ok, \"hpl --check-header: a @[c_ffi] declaration disagrees with the header; hpl prints which\"); static constexpr bool v = ok; };
}
#define HPL_MEMBER(x) namespace hpl_chk { \\
  template<class T, class = void> struct m_##x { static constexpr bool has = false; typedef none t; static constexpr unsigned long off() { return 0; } }; \\
  template<class T> struct m_##x<T, decltype(void(&T::x))> { static constexpr bool has = true; typedef decltype(T::x) t; static constexpr unsigned long off() { return __builtin_offsetof(T, x); } }; }
"

structure Check where
  decl : Nat
  arity : Bool := false
  variadic : Bool := false
  msg : String

def file (lay : Gear.Layout.Data) (src : String) (headers : List (String × Bool)) (decls : List Decl) : String × Array Check × Array (Option Nat) := Id.run do
  let mut lines : Array String := #[s!"// generated by hpl --check-header from {src}"]
  for (h, path) in headers do lines := lines.push (if path then s!"#include \"{h}\"" else s!"#include <{h}>")
  lines := lines ++ (prelude.splitOn "\n").toArray
  let mut checks : Array Check := #[]
  let mut owner : Array (Option Nat) := Array.replicate lines.size none
  let mut perDecl : Array (List (Want × String × String) × Want × String) := #[]
  for d in decls do
    let ps := (d.args.zip d.lean).zipIdx.foldl (fun acc ((a, (lb, isPtr)), i) =>
      let pp (w : Want) (c : String) := acc ++ [(w, c, s!"parameter {acc.length + 1} (`{lb}`)")]
      match a with
      | .val _ t sg => if isPtr then pp .cptr "size_t" else pp (wantOf lay t sg) (cValTy t sg)
      | .arr _ _ _ c | .sarr _ _ c =>
        let (el, cty) := match a with
          | .arr _ t sg _ => (wantOf lay t sg, cValTy t sg)
          | .sarr _ t _ => (if t == .f64 then Want.float 8 else Want.int 1 none, cTy t)
          | .val .. | .unit _ | .ref .. | .out .. | .str _ | .cell .. | .ring .. | .fn .. => (Want.void, "void")
        let nl := d.noLen.contains i
        let acc := acc ++ [(Want.ptrTo el, s!"{if c then "const " else ""}{if nl then "void" else cty}*", s!"parameter {acc.length + 1} (`{lb}`, its elements)")]
        if nl then acc else acc ++ [(Want.int 8 (some false), "size_t", s!"parameter {acc.length + 1} (`{lb}`, its length)")]
      | .ref _ t sg => pp (.ptrTo (wantOf lay t sg)) "const void*"
      | .out _ t sg => pp (.ptrTo (wantOf lay t sg)) "void*"
      | .str _ => pp (.ptrTo (.int 1 none)) "const char*"
      | .fn _ sig => pp .fnptr (cFnTy sig)
      | .unit _ | .cell .. | .ring .. => acc) []
    let core := match d.ret with | .io r => r | r => r
    let (rw, rc) := match core with
      | .unit | .inplace _ | .outs none _ => (Want.ignored, "void")
      | .val t sg | .outs (some (t, sg)) _ => if d.rptr then (.cptr, "size_t") else (wantOf lay t sg, cValTy t sg)
      | .fn sig => (.fnptr, cFnTy sig)
      | .io _ => (.ignored, "void")
    perDecl := perDecl.push (ps, rw, rc)
  let names := dedup (perDecl.toList.foldl (fun acc (ps, rw, _) => acc ++ (ps.foldl (fun a (w, _, _) => a ++ w.fields) []) ++ rw.fields) [])
  for n in names do
    lines := lines.push s!"HPL_MEMBER({n})"
    owner := owner.push none
  for (d, i) in decls.zipIdx do
    let (ps, rw, rc) := perDecl[i]!
    let F := s!"decltype({d.sym})"
    let proto := s!"{rc} {d.sym}({if ps.isEmpty then "void" else ", ".intercalate (ps.map (·.2.1))})"
    let push (ls : Array String) (os : Array (Option Nat)) (cks : Array Check) (c : Check) (cond T : String) :=
      (ls.push s!"static constexpr bool hpl_c{cks.size} = hpl_chk::show<{cks.size}, {T}, {cond}>::v;", os.push (some cks.size), cks.push c)
    let (l, o, c) := push lines owner checks { decl := i, arity := true, msg := s!"hpl's prototype `{proto}` has {ps.length} parameters; the header's function has another number, or `{d.sym}` is no function" }
      s!"hpl_chk::fn<{F}>::n == {ps.length}" F
    let (l, o, c) := push l o c { decl := i, arity := true, variadic := true, msg := s!"the header's `{d.sym}` is variadic: hpl's call passes the fixed parameters only, undefined behaviour in C (no vector-register count on x86-64, the wrong registers on AArch64 Apple); call it through a C function with fixed parameters" }
      s!"!hpl_chk::fn<{F}>::var" F
    lines := l; owner := o; checks := c
    for ((w, cty, what), j) in ps.zipIdx do
      let (l, o, c) := push lines owner checks { decl := i, msg := s!"{what}: leaner passes `{cty}`, which needs {w.text}" } (w.expr s!"hpl_chk::fn<{F}>::p<{j}>") s!"hpl_chk::fn<{F}>::p<{j}>"
      lines := l; owner := o; checks := c
    let (l, o, c) := push lines owner checks { decl := i, msg := s!"the result (`{d.rlean}`): hpl takes `{rc}`, which needs {rw.text}" } (rw.expr s!"hpl_chk::fn<{F}>::r") s!"hpl_chk::fn<{F}>::r"
    lines := l; owner := o; checks := c
  return ("\n".intercalate lines.toList ++ "\n", checks, owner)

private def showType (s : String) (n : Nat) : Option String := Id.run do
  for rest in (s.splitOn s!"show<{n}, ").drop 1 do
    let mut depth : Int := 0
    let mut args : Array String := #[]
    let mut cur : List Char := []
    let mut closed := false
    for ch in rest.toList do
      if depth == 0 && ch == '>' then closed := true; break
      if depth == 0 && ch == ',' then args := args.push (String.ofList cur.reverse); cur := []; continue
      if ch == '<' || ch == '(' || ch == '[' then depth := depth + 1
      if ch == '>' || ch == ')' || ch == ']' then depth := depth - 1
      cur := ch :: cur
    if closed && (String.ofList cur.reverse).trimAscii.toString == "false" then
      return some ((", ".intercalate args.toList).trimAscii.toString)
  return none

structure Record where
  decl : Nat
  msg : String
  header : String
  arity : Bool := false
  variadic : Bool := false

private def errorAt (name l : String) : Option (Nat × String) := do
  let rest ← (l.dropPrefix? s!"{name}:").map (·.toString)
  let (ln :: _ :: tl) := rest.splitOn ":" | none
  let n ← ln.toNat?
  let m ← (":".intercalate tl |>.splitOn "error: ")[1]?
  return (n, m.trimAscii.toString)

def records (name : String) (checks : Array Check) (owner : Array (Option Nat)) (out : String) : Except (List String) (List Record) := Id.run do
  let mut recs : Array Record := #[]
  for (c, n) in checks.toList.zipIdx do
    if let some t := showType out n then
      recs := recs.push { decl := c.decl, msg := s!"{c.msg}; the header has `{t}`", header := t, arity := c.arity, variadic := c.variadic }
  let mut other : Array String := #[]
  for l in out.splitOn "\n" do
    match errorAt name l with
    | some (ln, m) =>
      match owner[ln - 1]?.join.bind (checks[·]?) with
      | some c =>
        unless m.contains "static assertion failed" || recs.any (·.decl == c.decl) do
          recs := recs.push { decl := c.decl, msg := s!"the headers declare no function of this name (the compiler: {m})", header := m, arity := true }
      | none => if !m.contains "static assertion failed" then other := other.push l
    | none => if l.contains "error:" && !(l.startsWith s!"{name}:") then other := other.push l
  if !other.isEmpty then return .error other.toList
  let bad := recs.filter (·.arity) |>.map (·.decl)
  let var := recs.filter (·.variadic) |>.map (·.decl)
  let keep (r : Record) := if var.contains r.decl then r.variadic else r.arity || !bad.contains r.decl
  return .ok ((recs.filter keep).toList.mergeSort (·.decl ≤ ·.decl))

end Hpl.HeaderCheck
