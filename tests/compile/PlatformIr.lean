import Leaner.Annot.Expect
import Hpl.Pass.Redirect
import Hpl.Back.RtStart
import Hpl.Front.Import.RtEntry

open Hpl

@[expect elab]
def platformRows (t : Target.Target) : Bool :=
  let p : Platform.Platform := ⟨"", [], "", ""⟩
  let header := Live.print (RtStart.pieces p false none (target := t))
  let vals := t.platformTests
  vals.length == 5 && (vals.map (·.1)).eraseDups.length == vals.length &&
    vals.all fun (sym, v) =>
      let key := ((sym.drop 5).toString).toUpper
      header.contains s!"#define HPL_{key} {v.toNat}\n" &&
      (Rt.order.any fun r => r.entry.leanSym == some sym) &&
      let name := Lean.Name.mkSimple sym
      let t : Place.TL := match v with | .nat _ => .nat | .flag _ => .bool
      let e : ExtFn := { name, kind := .standard sym, params := [], ret := t.lay }
      let d : Decl := { name := `f, formals := [], ret := t, body := .let 0 t false (.prim name []) (.ret 0) }
      let src : Program := { decls := [d], exts := [e] }
      let body : Option Code := (Import.platformFold vals src).decls.head?.map (·.body)
      match body, v with
      | some (.let _ _ _ (.lit (.nat n)) _), .nat m => n == m
      | some (.let _ _ _ (.lit (.bool b)) _), .flag c => b == c
      | _, _ => catchall% false

def flags (os : Target.OS) (bits := 64) : List Target.PlatformValue :=
  (os.platformTests bits).map (·.2)

#guard Target.all.all platformRows
#guard Target.all.all fun t => t.platformTests.lookup "lean_system_platform_nbits" == some (.nat t.bits)
#guard flags .windows == [.nat 64, .flag true, .flag false, .flag false, .flag false]
#guard flags .osx == [.nat 64, .flag false, .flag true, .flag false, .flag false]
#guard flags .linux == [.nat 64, .flag false, .flag false, .flag true, .flag false]
#guard flags .emscripten 32 == [.nat 32, .flag false, .flag false, .flag false, .flag true]
#guard flags .wasi 32 == [.nat 32, .flag false, .flag false, .flag false, .flag false]
