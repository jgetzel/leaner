import Lean.Compiler.LCNF.AlphaEqv
import Hpl.Front.LcnfWalk
import Leaner.Annot.Expect
import Hpl.Front.Import.Code
import Hpl.Front.Import.Clone
import Lean.Compiler.LCNF.PhaseExt
import Lean.Data.Json

open Lean Compiler.LCNF Hpl.Import

def viaRef {α : Type} (tr : IO.Ref ImportTables) (x : ImportTables → CoreM (α × ImportTables)) : CoreM α := do
  let (a, t) ← x (← tr.get)
  tr.set t
  return a

@[noinline, expect elab] def sign : Bool := true
@[noinline] def magnitude : Float := Float.ofScientific 5 sign 1
@[noinline] def nested : Float := magnitude

def expansion (ids : Array FVarId) : CoreM (Array (Hpl.Ty.Lean × String)) := do
  let array := mkApp (mkConst ``Array) (mkConst ``UInt32)
  let mut ctx : Ctx := { decl := `caller, cx := ImportCx.ofEnv {} (← getEnv) }
  let mut state : Hpl.Import.St := {}
  for id in ids do
    ctx := { ctx with refine := ctx.refine.insert id array, known := ctx.known.insert id false }
    let st : Static := { name := `dummy, key := .natTy, elem := .u8, vals := #[], ret := .obj, e := .lit (.nat 8) }
    state := { state with
      vars := state.vars.insert id (90, .obj), statics := state.statics.insert id st,
      monoTys := state.monoTys.insert id (mkConst ``PUnit), natLits := state.natLits.insert id 91, jps := state.jps.insert id (92, []) }
  let d : LetDecl .pure := { fvarId := ⟨`result⟩, binderName := `result, type := mkConst ``Float, value := .const `nested [] #[] }
  let ((.alias (x, .f64), out), _) ← runTables { cx := ImportCx.ofEnv {} (← getEnv) } {} (fun _ => (importLet d).build ctx state) | throwError "expected a floating point constant"
  unless out.keys[x]? == some (.const ``Float) do throwError "wrong nested result"
  for id in ids do
    unless out.vars[id]? == some (90, .obj) && out.statics[id]?.any (·.name == `dummy) && out.monoTys[id]? == some (mkConst ``PUnit)
        && out.natLits[id]? == some 91 && out.jps[id]? == some (92, []) do throwError "caller variables changed"
  return out.pre.map fun (_, t, e) => (t.key, reprStr e)

#eval show CoreM Unit from do
  let mut ids := #[]
  for n in [`sign, `magnitude, `nested] do
    let some (ds, _) ← litConst? n | throwError "missing constant {n}"
    ids := ids ++ ds.map (·.fvarId)
  let collided ← expansion ids
  let renamed ← expansion (ids.map fun x => ⟨x.name.str "fresh"⟩)
  unless collided == renamed && collided.any (·.1 == .boolTy) do throwError "scope leaked {repr collided} {repr renamed}"

structure Sample where
  x : Float
  y : UInt32

@[noinline] def onRef (r : ST.Ref s Sample) : ST s UInt32 := do return (← r.get).y
@[noinline] def viaState (ps : Array Sample) (s : Nat) : Array Sample × Nat :=
  (ps.mapM (m := StateM Nat) fun e => modifyGet fun x => ({ e with y := x.toUInt32 }, x + 1)).run s
@[noinline] def viaIO (ps : Array Sample) : IO (Array UInt32) :=
  ps.mapM fun p => do IO.println p.y; return p.y
@[noinline] def mapSelf (ps : Array Sample) : Array Sample := ps.map id
@[noinline] def mapZero (ps : Array Sample) : Array Nat := ps.map fun _ => 0
@[noinline] def over {α : Type} (x : α) : Nat → α
  | 0 => x
  | n + 1 => over x n
@[noinline] def applyOver (n : Nat) := over (fun m : Nat => m + n) n n

#eval show CoreM Unit from do
  let reg ← IO.mkRef ({} : ImportTables)
  let ms ← localMonos
  let keys ← Hpl.MapLoop.keyTypes ms
  let shaped := Hpl.MapLoop.loopNames ms
  let sample := Hpl.Ty.Lean.const ``Sample
  let arr (t : Hpl.Ty.Lean) := Hpl.Ty.Lean.app ``Array [] [t]
  let mut checked := 0
  let mut sawRef := false
  for d in ms do
    let loop := shaped.contains d.name && [`viaState, `viaIO, `mapZero, `mapSelf].any (Hpl.Prim.hostedIn · d.name)
    let ref := Hpl.Prim.base d.name == `onRef
    unless loop || ref || d.name == `applyOver do continue
    let (decl, _, _) ← viaRef reg (importDecl { cx := ImportCx.ofEnv {} (← getEnv) } · d (types := keys.getD d.name {}))
    let ts := decl.keyMap
    if loop then
      let target := if d.name.toString.contains "mapZero" then arr .natTy else
        if d.name.toString.contains "viaIO" then Hpl.Ty.Lean.app ``EST.Out [] [.const ``IO.Error, .anyTy, arr .u32Ty] else
        if d.name.toString.contains "viaState" then Hpl.Ty.Lean.app ``Prod [] [arr sample, .natTy] else arr sample
      unless decl.ret.key == target do throwError "{d.name} returned {decl.ret.key} instead of {target}"
      checked := checked + 1
    for (_, t, _, e) in decl.body.letList do
      if let .prim ``Array.uget _ := e then
        unless t.key == sample do throwError "{d.name} read {t.key}"
      if let .proj (.scalar ..) a := e then
        unless ts[a.var]? == some sample do throwError "{d.name} projection on {ts[a.var]?}"
        if ref then sawRef := true
      if let .ap a _ := e then
        if d.name == `applyOver then
          unless ts[a.var]? == some (.arrow .natTy .natTy) do throwError "wrong overapplication {ts[a.var]?}"
          checked := checked + 1
  unless sawRef do throwError "missing ST projection"
  unless checked == 5 do throwError "expected four loops and one overapplication, found {checked}"

#eval show CoreM Unit from do
  let loops := (← localMonos).filter fun d => !d.params.isEmpty
  let flat := fun t => pure (t == mkConst ``Sample)
  let (out, extra, inPlace, _) ← Hpl.MapLoop.retype flat (fun _ => pure false) loops
  let some zero := out.find? (Hpl.Prim.hostedIn `mapZero ·.name) | throwError "missing constant map"
  if inPlace.contains zero.name then throwError "constant result treated as a filler"
  let some same := out.find? (Hpl.Prim.hostedIn `mapSelf ·.name) | throwError "missing identity map"
  unless inPlace.contains same.name && !extra.any (Hpl.Prim.hostedIn `mapSelf ·.name) do throwError "identity result lost its element type"
  let some original := loops.find? (·.name == same.name) | throwError "missing original identity map"
  let .code body := original.value | throwError "missing identity body"
  let observed := Hpl.Lcnf.mapLets (fun d k =>
    match d.value with
    | .const g us #[t, .fvar a, _, x, h] =>
      if Hpl.Prim.op? g == some (.arr .arr .uset) && !same.params.any (·.fvarId == a) then
        let i : FVarId := ⟨d.fvarId.name.str "otherIndex"⟩
        let v : FVarId := ⟨d.fvarId.name.str "otherWrite"⟩
        .let { d with fvarId := i, type := mkConst ``USize, value := .lit (.usize 0) }
          (.let { d with fvarId := v, value := .const g us #[t, .fvar a, .fvar i, x, h] } (.let d k))
      else .let d k
    | _ => .let d k) body
  if body.alphaEqv observed then throwError "missing second consumer of the placeholder"
  let shared := loops.map fun d => if d.name == same.name then { d with value := .code observed } else d
  let (_, more, reused, _) ← Hpl.MapLoop.retype flat (fun _ => pure false) shared
  if reused.contains same.name || more.any (Hpl.Prim.hostedIn `mapSelf ·.name) then
    throwError "overwrote a filler with another live use"

@[noinline] def chained (ps : Array Sample) : Array Float :=
  ((ps.map fun p => { p with y := p.y + 1 }).map id).map fun p => p.x

#eval show CoreM Unit from do
  let reg ← IO.mkRef ({} : ImportTables)
  let ms ← localMonos
  let keys ← Hpl.MapLoop.keyTypes ms
  let reversed ← Hpl.MapLoop.keyTypes ms.reverse
  let shaped := Hpl.MapLoop.loopNames ms
  let some caller ← getMonoDecl? `chained | throwError "missing map chain"
  let .code body := caller.value | throwError "missing map chain body"
  let callees := constRefs body {}
  let mut chain := 0
  for d in ms do
    unless callees.contains d.name && shaped.contains d.name do continue
    let (decl, _, _) ← viaRef reg (importDecl { cx := ImportCx.ofEnv {} (← getEnv) } · d (types := keys.getD d.name {}))
    let (other, _, _) ← viaRef reg (importDecl { cx := ImportCx.ofEnv {} (← getEnv) } · d (types := reversed.getD d.name {}))
    unless other.keySig == decl.keySig && other.keyMap == decl.keyMap do throwError "order-dependent map types for {d.name}"
    for (_, t, _, e) in decl.body.letList do
      if let .prim ``Array.uget _ := e then
        unless t.key == .const ``Sample do throwError "{d.name} read {t.key}"
        chain := chain + 1
  unless chain == 3 do throwError "expected three chained reads, found {chain}"

@[noinline] def sharedEmpties (b : ByteArray) (s : String) : Array ByteArray × Array String := (#[b], #[s])

@[noinline] def across (ps : Array Sample) (ns : List Nat) : Nat :=
  let ids := ps.map (·.y)
  let n := ps.foldl (fun n p => n + p.y.toNat) 0
  ns.foldl (fun n i => n + ids[i]!.toNat) n

#eval show CoreM Unit from do
  let reg ← IO.mkRef ({} : ImportTables)
  let ms ← localMonos
  let keys ← Hpl.MapLoop.keyTypes ms
  let some d ← getMonoDecl? `sharedEmpties | throwError "missing shared array producer"
  let (decl, _, _) ← viaRef reg (importDecl { cx := ImportCx.ofEnv {} (← getEnv) } · d)
  let mut consumers := #[]
  for (_, t, _, e) in decl.body.letList do
    if let .prim ``Array.push [_, a, v] := e then
      unless decl.keyMap[a.var]? == some (.app ``Array [] [.anyTy]) && t.key.elem? == decl.keyMap[v.var]? do
        throwError "conflicting array type {decl.keyMap[a.var]?} for {t.key}"
      consumers := consumers.push a.var
  unless consumers.size == 2 && consumers[0]? == consumers[1]? do throwError "expected one shared empty array"
  let mut transfers := 0
  for d in ms do
    unless d.name == `across || Hpl.Prim.hostedIn `across d.name do continue
    let (decl, _, _) ← viaRef reg (importDecl { cx := ImportCx.ofEnv {} (← getEnv) } · d (types := keys.getD d.name {}))
    for (_, _, _, e) in decl.body.letList do
      if let .call g (a :: _) := e then
        if g.toString.contains "List.foldl" then
          unless decl.keyMap[a.var]? == some (.app ``Array [] [.u32Ty]) do throwError "lost element at {g}: {decl.keyMap[a.var]?}"
          transfers := transfers + 1
  unless transfers >= 2 do throwError "missing map result transfers"

@[noinline] def sharedTails (b : ByteArray) (s : String) (n : Nat) :
    List (Except Nat ByteArray) × List (Except Nat String) :=
  ([.ok b, .error n], [.ok s, .error n])

#eval show CoreM Unit from do
  let reg ← IO.mkRef ({} : ImportTables)
  let some d ← getMonoDecl? `sharedTails | throwError "missing shared tail producer"
  let (decl, _, _) ← viaRef reg (importDecl { cx := ImportCx.ofEnv {} (← getEnv) } · d)
  let except (t : Hpl.Ty.Lean) := Hpl.Ty.Lean.app ``Except [] [.natTy, t]
  let tail := Hpl.Ty.Lean.listOf (except .anyTy)
  let mut consumers := #[]
  for (_, t, _, e) in decl.body.letList do
    let .ctor 1 2 _ _ [(_, x), (_, xs)] := e | continue
    let some key := decl.keyMap[x.var]? | throwError "missing list head"
    unless decl.keyMap[xs.var]? == some tail && t.key == Hpl.Ty.Lean.listOf key do throwError "lost shared tail type in {t.key}"
    consumers := consumers.push key
  for ty in #[Hpl.Ty.Lean.anyTy, .const ``String, .const ``ByteArray] do
    unless consumers.contains (except ty) do throwError "missing list head {except ty}"

@[noinline] def captured (ss : Array String) (n : Nat) : Array Sample :=
  let rows := ss.map (·.toUTF8)
  (Array.range n).map fun i => { x := i.toFloat, y := (rows[i]?.map (·.size.toUInt32)).getD 0 }

#eval show CoreM Unit from do
  let reg ← IO.mkRef ({} : ImportTables)
  let ms := (← localMonos).filter (!·.params.isEmpty)
  let keys ← Hpl.MapLoop.keyTypes ms
  let (_, extra, _, outs) ← Hpl.MapLoop.retype (fun t => pure (t == mkConst ``Sample)) (fun _ => pure false) ms
  let keys := Hpl.MapLoop.withOutputKeys outs keys
  let some d := extra.find? (Hpl.Prim.hostedIn `captured ·.name) | throwError "missing output loop"
  let (decl, _, _) ← viaRef reg (importDecl { cx := ImportCx.ofEnv {} (← getEnv), outs } · d (types := keys.getD d.name {}))
  let mut seen := 0
  for (_, t, _, e) in decl.body.letList do
    let .prim g (_ :: a :: _) := e | continue
    let some key := decl.keyMap[a.var]? >>= (·.elem?) | continue
    if g == ``Array.getInternal || g == ``Array.uget then
      unless t.key == key do throwError "{g} read {t.key} from array of {key}"
      seen := seen + 1
    if g == ``Array.push then
      unless key == .const ``Sample && t.key.elem? == some key do throwError "wrong output type {t.key}"
      seen := seen + 1
  unless seen == 3 do throwError "expected input and capture reads and output write"

#eval show CoreM Unit from do
  let reg ← IO.mkRef ({} : ImportTables)
  let arr (k : Hpl.Ty.Lean) := Hpl.Ty.Lean.app ``Array [] [k]
  let pair := Hpl.Ty.Lean.app ``Prod [] [.anyTy, .natTy]
  for (root, elem) in [(``Array.zipIdx, pair), (``Lean.Json.render, .const ``Std.Format)] do
    let mut seen : NameSet := {}
    let mut todo := [root]
    let mut writes := 0
    let mut values := 0
    while !todo.isEmpty do
      let g :: rest := todo | break
      todo := rest
      if seen.contains g then continue
      seen := seen.insert g
      let some d ← monoDecl? g | throwError "missing library declaration {g}"
      let (decl, _, _) ← viaRef reg (importDecl { cx := ImportCx.ofEnv {} (← getEnv) } · d (name := g.str "_hpl_lib"))
      let (clone, _, _) ← viaRef reg (instImport { cx := ImportCx.ofEnv {} (← getEnv) } · d (g.str "_hpl_lib") #[] #[] false)
      for (_, t, _, e) in decl.body.letList do
        let .prim h args := e | continue
        if h == ``Array.uset then
          let some a := args[1]? | throwError "missing buffer"
          unless t.key == arr .anyTy && decl.keyMap[a.var]? == some (arr .anyTy) && decl.ret.key == arr elem do
            throwError "incorrect storage or output in {g}"
          let some x := args[3]? | throwError "missing write operand"
          if decl.keyMap[x.var]? == some elem then
            unless clone.keyMap[x.var]? == some elem do throwError "wrong live value {clone.keyMap[x.var]?} in {g}"
            values := values + 1
          writes := writes + 1
        else if t.key == arr elem then
          todo := h :: todo
    unless writes == 2 do throwError "missing shared map buffer in {root}"
    unless values == 1 do throwError "missing live write in {root}"

@[noinline] def paramMap {α β : Type} (xs : Array α) (y : β) : Array (α × β) :=
  xs.map fun x => (x, y)

#eval show CoreM Unit from do
  let reg ← IO.mkRef ({} : ImportTables)
  let mut seen := 0
  let ms ← localMonos
  let shaped := Hpl.MapLoop.loopNames ms
  for d in ms do
    unless shaped.contains d.name && Hpl.Prim.hostedIn `paramMap d.name do continue
    let inst := d.params.map fun p => if p.type.isConstOf ``lcAny then some (Hpl.Ty.u64, mkConst ``UInt64) else none
    let (decl, _, _) ← viaRef reg (instImport { cx := ImportCx.ofEnv {} (← getEnv) } · d (d.name.str "_hpl_lib") inst #[] false)
    for (_, t, _, e) in decl.body.letList do
      let .ctor 0 2 _ _ _ := e | continue
      unless t.key == .app ``Prod [] [.anyTy, .u64Ty] do throwError "wrong map specialization {t.key}"
      seen := seen + 1
  unless seen == 1 do throwError "missing specialized map value"

@[noinline] def nestedMap (xs : Array (Array Float)) (y : Float) : Array (Array Float) :=
  xs.map (·.map (· * y))

#eval show CoreM Unit from do
  let reg ← IO.mkRef ({} : ImportTables)
  let ms := (← localMonos).filter (!·.params.isEmpty)
  let keys ← Hpl.MapLoop.keyTypes ms
  let rev ← Hpl.MapLoop.keyTypes ms.reverse
  let f := Hpl.Ty.Lean.const ``Float
  let arr (k : Hpl.Ty.Lean) := Hpl.Ty.Lean.app ``Array [] [k]
  let (_, extra, _, outs) ← Hpl.MapLoop.retype (fun _ => pure true) (fun _ => pure false) ms
  let keys := Hpl.MapLoop.withOutputKeys outs keys
  let rev := Hpl.MapLoop.withOutputKeys outs rev
  let mut reads := #[]
  let mut writes := 0
  let shaped := Hpl.MapLoop.loopNames ms
  for d in ms ++ extra do
    unless (shaped.contains d.name || Hpl.MapLoop.isOut outs d.name) && Hpl.Prim.hostedIn `nestedMap d.name do continue
    let (decl, _, _) ← viaRef reg (importDecl { cx := ImportCx.ofEnv {} (← getEnv), outs } · d (types := keys.getD d.name {}))
    let (other, _, _) ← viaRef reg (importDecl { cx := ImportCx.ofEnv {} (← getEnv), outs } · d (types := rev.getD d.name {}))
    unless other.keySig == decl.keySig && other.keyMap == decl.keyMap do throwError "order-dependent nested map types for {d.name}"
    for (_, t, _, e) in decl.body.letList do
      if let .prim ``Array.uget _ := e then
        unless decl.ret.key == arr t.key do throwError "wrong nested map result {decl.ret.key} for {t.key}"
        reads := reads.push t.key
      if let .prim ``Array.push [_, a, v] := e then
        unless t.key == arr (arr f) && decl.keyMap[a.var]? == some t.key && decl.keyMap[v.var]? == some (arr f) do
          throwError "wrong nested map write {decl.keyMap[v.var]?} to {t.key}"
        writes := writes + 1
  unless reads.contains f && reads.contains (arr f) && writes == 1 do throwError "missing nested map operations"

@[noinline] def chooseArray (n : Nat) (b : Bool) (x : UInt64) : Nat :=
  let a := if b then over #[x, x + 1, x + 2] n else #[x]
  a.size

#eval show CoreM Unit from do
  let some d ← getMonoDecl? `chooseArray | throwError "missing polymorphic array producer"
  let ((decl, _, _), _) ← importDecl { cx := ImportCx.ofEnv {} (← getEnv) } {} d
  let mut seen := false
  for (_, t, _, e) in decl.body.letList do
    let .call g _ := e | continue
    unless Hpl.Prim.base g == `over do continue
    unless t.key == .app ``Array [] [.u64Ty] do throwError "polymorphic array result {t.key}"
    seen := true
  unless seen do throwError "missing polymorphic array call"

@[noinline] def indexedChain (ps : Array Sample) (b : Bool) : Array Sample :=
  let xs := if b then ps.map id else ps.map fun s => { s with y := 0 }
  xs.mapIdx fun i x => { x with y := x.y + i.toUInt32 }

#eval show CoreM Unit from do
  let ms ← localMonos
  let sample := mkConst ``Sample
  let keys ← Hpl.MapLoop.keyTypes ms
  let rev ← Hpl.MapLoop.keyTypes ms.reverse
  let mut seen := 0
  for d in ms do
    unless Hpl.Prim.hostedIn `indexedChain d.name do continue
    let k := keys.getD d.name {}
    for v in k.reads do
      unless k.vars[v]? == some sample && (rev.getD d.name {}).vars[v]? == some sample do
        throwError "lost array read through a join or forwarding entry in {d.name}"
      seen := seen + 1
  unless seen >= 2 do throwError "missing chained array reads"

#eval show CoreM Unit from do
  let ms ← localMonos
  let some loop := ms.find? (Hpl.Prim.hostedIn `mapSelf ·.name) | throwError "missing map"
  let entry := loop.name.str "entry"
  let extra : Param .pure := { binderName := `extra, fvarId := ⟨`extra⟩, type := erasedExpr, borrow := false }
  let peeled := { loop with name := entry, params := #[extra] ++ loop.params, type := mkForall `extra .default erasedExpr loop.type }
  let shifted := ms.map fun d => Id.run do
    unless d.name == `mapSelf do return d
    let .code c := d.value | return d
    let body := Hpl.Lcnf.mapLets (fun l k => match l.value with
      | .const g us args => if g == loop.name then .let { l with value := .const entry us (#[.erased] ++ args) } k else .let l k
      | _ => .let l k) c
    return { d with value := .code body }
  let keys ← Hpl.MapLoop.keyTypes (shifted.push peeled)
  for g in [entry, loop.name] do
    let k := keys.getD g {}
    unless !k.reads.isEmpty && k.reads.all (fun v => k.vars[v]? == some (mkConst ``Sample)) do
      throwError "lost array read when the recursive call changed position in {g}"

@[noinline] def appendMapped (base : Array Sample) (indices : Array Nat) : Array Sample :=
  base ++ indices.map fun i => { x := i.toFloat, y := i.toUInt32 }

#eval show CoreM Unit from do
  let some d ← getMonoDecl? `appendMapped | throwError "missing map consumer"
  let group ← Hpl.MapLoop.reachable #[d] monoDecl?
  unless group.size > 1 do throwError "did not find separately compiled map producer"
  let ks ← Hpl.MapLoop.keyTypes group
  let ((out, _, _), _) ← importDecl { cx := ImportCx.ofEnv {} (← getEnv) } {} d (types := ks.getD d.name {})
  let arr := Hpl.Ty.Lean.app ``Array [] [.const ``Sample]
  let mut seen := false
  for (_, t, _, e) in out.body.letList do
    let .prim f as := e | continue
    unless Hpl.Prim.op? f == some (.arr .arr .append) do continue
    unless t.key == arr && (as.reverse.take 2).all (fun v => out.keyMap[v.var]? == some arr) do
      throwError "map result lost its element type at append"
    seen := true
  unless seen do throwError "missing append"

@[noinline] def trimRows (xs : Array (Array UInt32)) : Array (Array UInt32) :=
  xs.map fun row => (row.shrink 2).shrink 1

#eval show CoreM Unit from do
  let ms ← localMonos
  let reg ← IO.mkRef ({} : ImportTables)
  let arr (e : Lean.Expr) := mkApp (mkConst ``Array) e
  let rows := arr (arr (mkConst ``UInt32))
  let mut seen := 0
  for ds in [ms, ms.reverse] do
    let keys ← Hpl.MapLoop.keyTypes ds
    for d in ds do
      unless Hpl.Prim.hostedIn `trimRows d.name do continue
      let k := keys.getD d.name {}
      if k.reads.isEmpty then continue
      unless k.ret == some rows do throwError "opaque map result in {d.name}"
      let (decl, _, _) ← viaRef reg (importDecl { cx := ImportCx.ofEnv {} (← getEnv) } · d (types := k))
      for (_, t, _, e) in decl.body.letList do
        let .prim ``Array.uset [_, a, _, _, _] := e | continue
        unless t.key == Hpl.Ty.Lean.ofExpr rows && decl.keyMap[a.var]? == some t.key do
          throwError "lost map storage type in {d.name}"
        seen := seen + 1
  unless seen >= 4 do throwError "missing placeholder or write"

@[noinline] def updateOpaque [Monad m] (xs : Array NonScalar) (f : NonScalar → m NonScalar) (i : USize) :
    m (Array NonScalar) := do
  if h : i.toNat < xs.size then
    let x := xs.uget i h
    let y ← f x
    return xs.uset i y h
  else return xs

@[noinline] def updateConcrete [Monad m] (xs : Array Nat) (f : Nat → m Nat) (i : USize) :
    m (Array Nat) := do
  if h : i.toNat < xs.size then
    let x := xs.uget i h
    let y ← f x
    return xs.uset i (y + 1) h
  else return xs

#eval show CoreM Unit from do
  let reg ← IO.mkRef ({} : ImportTables)
  let ms ← localMonos
  for (root, k) in [(`updateOpaque, Hpl.Ty.Lean.anyTy), (`updateConcrete, Hpl.Ty.Lean.natTy)] do
    let arr := Hpl.Ty.Lean.app ``Array [] [k]
    let mut readers := #[]
    let mut writers := #[]
    for d in ms do
      unless root.isPrefixOf d.name do continue
      let (decl, _, _) ← viaRef reg (importDecl { cx := ImportCx.ofEnv {} (← getEnv) } · d)
      for (_, t, _, e) in decl.body.letList do
        match e with
        | .prim ``Array.uget [_, a, _, _] =>
          unless t.key == k && decl.keyMap[a.var]? == some arr do
            throwError "wrong read in {d.name}: {t.key} from {decl.keyMap[a.var]?}"
          readers := readers.push d.name
        | .prim ``Array.uset [_, a, _, _, _] =>
          unless t.key == arr && decl.keyMap[a.var]? == some arr do
            throwError "wrong update in {d.name}: {t.key} from {decl.keyMap[a.var]?}"
          writers := writers.push d.name
        | _ => pure ()
    unless readers.any (fun r => writers.any (fun w => w.getPrefix == r)) do
      throwError "missing captured update for {root}: {readers} {writers}"

@[noinline] def updateWitness (xs : Array Nat) (v : NonScalar) : Array Nat :=
  xs.push v.val

@[noinline] def readMixed (xs : Array (NonScalar × Nat)) (i : USize) (h : i.toNat < xs.size) :=
  xs.uget i h

#eval show CoreM Unit from do
  let reg ← IO.mkRef ({} : ImportTables)
  let mut push := false
  let mut read := false
  for d in ← localMonos do
    unless Hpl.Prim.base d.name == `updateWitness || Hpl.Prim.base d.name == `readMixed do continue
    let (decl, _, _) ← viaRef reg (importDecl { cx := ImportCx.ofEnv {} (← getEnv) } · d)
    for (_, t, _, e) in decl.body.letList do
      match e with
      | .prim ``Array.push [_, _, _] =>
        unless t.key == .app ``Array [] [.natTy] do throwError "lost independent concrete evidence {t.key}"
        push := true
      | .prim ``Array.uget _ =>
        unless t.key == .app ``Prod [] [.anyTy, .natTy] do throwError "wrong mixed element type {t.key}"
        read := true
      | _ => pure ()
  unless push && read do throwError "missing mixed opaque operations"

@[noinline] def chooseEither {α : Type} (b : Bool) (x y : α) : α := if b then x else y

@[noinline] def chooseZero (b : Bool) (v : NonScalar) : Nat := chooseEither b v.val 0

#eval show CoreM Unit from do
  let reg ← IO.mkRef ({} : ImportTables)
  let mut found := false
  for d in ← localMonos do
    unless Hpl.Prim.base d.name == `chooseZero do continue
    let (decl, _, _) ← viaRef reg (importDecl { cx := ImportCx.ofEnv {} (← getEnv) } · d)
    for (_, t, _, e) in decl.body.letList do
      if let .call f _ := e then
        unless Hpl.Prim.base f == `chooseEither do continue
        unless t.key == .natTy do throwError "lost zero witness {t.key}"
        found := true
  unless found do throwError "missing concrete zero call"

@[noinline] def sourceOpaque (n : Nat) : Array NonScalar := #[⟨n⟩]
@[noinline] def sourceConcrete (n : Nat) : Array Nat := #[n]
@[noinline] def sourcePair (n : Nat) : Array NonScalar × Array Nat :=
  (sourceOpaque n, sourceConcrete n)
@[noinline] def sourceUse (k : String → Array NonScalar) (s : String) := (k s).size
@[noinline] def sourceLift (s : String) := sourceUse (fun t => sourceOpaque t.length) s
@[noinline] def sourceMany (x : α) : Array α := #[x]
@[noinline] def sourceMixed (n m : Nat) : Array NonScalar × Array Nat :=
  (sourceMany (NonScalar.mk n), sourceMany m)

#eval show CoreM Unit from do
  let reg ← IO.mkRef ({} : ImportTables)
  let mut seen := #[]
  for d in ← localMonos do
    unless d.name == `sourcePair || d.name == `sourceMixed || (`sourceLift).isPrefixOf d.name do continue
    let (decl, _, _) ← viaRef reg (importDecl { cx := ImportCx.ofEnv {} (← getEnv) } · d)
    for (_, t, _, e) in decl.body.letList do
      let .call g _ := e | continue
      let target := Hpl.Prim.base g
      unless [`sourceOpaque, `sourceConcrete, `sourceMany].contains target do continue
      let elem := if target == `sourceOpaque then Hpl.Ty.Lean.anyTy else .natTy
      unless t.key == .app ``Array [] [elem] do throwError "wrong call result in {d.name}: {g} returned {t.key}"
      seen := seen.push (d.name, target)
  unless seen.contains (`sourcePair, `sourceOpaque) && seen.contains (`sourcePair, `sourceConcrete) &&
      seen.any (fun (d, g) => d != `sourceLift && (`sourceLift).isPrefixOf d && g == `sourceOpaque) &&
      seen.contains (`sourceMixed, `sourceMany) do throwError "missing source result evidence {seen}"

@[noinline] def nestedChoice (xs : List (List (Option Sample))) (n : Nat) : Option (Array (Array Sample)) :=
  xs.toArray.mapM fun row => do
    let ys ← row.toArray.mapM id
    if ys.size == n then some ys else none

#eval show CoreM Unit from do
  let reg ← IO.mkRef ({} : ImportTables)
  let ms ← localMonos
  let arr (t : Hpl.Ty.Lean) := Hpl.Ty.Lean.app ``Array [] [t]
  let opt (t : Hpl.Ty.Lean) := Hpl.Ty.Lean.app ``Option [] [t]
  let row := arr (.const ``Sample)
  for ds in [ms, ms.reverse] do
    let ks ← Hpl.MapLoop.keyTypes ds
    let shaped := Hpl.MapLoop.loopNames ds
    let mut seen := false
    for d in ds do
      unless Hpl.Prim.hostedIn `nestedChoice d.name && shaped.contains d.name do continue
      let (decl, _, _) ← viaRef reg (importDecl { cx := ImportCx.ofEnv {} (← getEnv) } · d (types := ks.getD d.name {}))
      for (_, t, _, e) in decl.body.letList do
        let .proj (.obj 0) a := e | continue
        if t.key != row then continue
        unless decl.keyMap[a.var]? == some (opt row) && decl.ret.key == opt (arr row) do
          throwError "wrong nested projection owner {decl.keyMap[a.var]?} or return {decl.ret.key}"
        seen := true
    unless seen do throwError "missing nested projection"

@[noinline] def captureMapped (xs : Array Sample) (ns : Array Nat) : Option (Nat → Float) :=
  let ys := xs.map fun p => { p with y := p.y + 1 }
  some fun i => (ys.getD (ns.getD i 0) ⟨0, 0⟩).x

#eval show CoreM Unit from do
  let reg ← IO.mkRef ({} : ImportTables)
  let ms ← localMonos
  let keys ← Hpl.MapLoop.keyTypes ms
  let mut reads := #[]
  for d in ms do
    unless (`captureMapped).isPrefixOf d.name && d.name != `captureMapped do continue
    let (alone, _, _) ← viaRef reg (importDecl { cx := ImportCx.ofEnv {} (← getEnv) } · d)
    let (group, _, _) ← viaRef reg (importDecl { cx := ImportCx.ofEnv {} (← getEnv) } · d (types := keys.getD d.name {}))
    unless alone.keyMap == group.keyMap && alone.keySig == group.keySig do
      throwError "lost captured map type in standalone import of {d.name}"
    for (_, t, _, e) in alone.body.letList do
      let .prim ``Array.getInternal [_, a, _, _] := e | continue
      unless alone.keyMap[a.var]? == some (.app ``Array [] [t.key]) do
        throwError "wrong captured owner {alone.keyMap[a.var]?} for {t.key}"
      reads := reads.push t.key
  unless reads.contains (.const ``Sample) && reads.contains .natTy do
    throwError "missing captured reads {reads}"

namespace SharedApplication

@[noinline] def applyRows (xs : List α) (f : List α → β) : β := f xs
@[noinline] def atRows (xs : List α) (f : List α → Nat → Nat) (n : Nat) : Nat := f xs n

@[noinline] def evaluated (n : Nat) (f : List (Except Nat String) → Nat → Nat) (g : List (Except Nat ByteArray) → Nat → Nat) :=
  (applyRows [.error n] f n, applyRows [.error n] g n)

@[noinline] def captured (n : Nat) (f : List (Except Nat String) → Nat → Nat) (g : List (Except Nat ByteArray) → Nat → Nat) :=
  (atRows [.error n] f, atRows [.error n] g)

class Row (α : Type) where
  read : String → IO (List α)

@[noinline] def fetch [Row α] (s : String) : IO (List α) := Row.read s

@[noinline] def grouped [Row α] (entries : List String) (tag : String) : IO (List α) := do
  match entries.filter (· != tag) with
  | [] => return []
  | [s] => fetch s
  | xs => return (← xs.flatMapM fetch).reverse

#eval show CoreM Unit from do
  let reg ← IO.mkRef ({} : ImportTables)
  let row := Hpl.Ty.Lean.app ``Except [] [.natTy, .anyTy]
  for name in [``evaluated, ``captured] do
    let some d ← getMonoDecl? name | throwError "missing {name}"
    let (decl, _, _) ← viaRef reg (importDecl { cx := ImportCx.ofEnv {} (← getEnv) } · d)
    let mut uses := #[]
    for (_, t, _, e) in decl.body.letList do
      let some xs := (match e with
        | .call g xs => if Hpl.Prim.base g == ``applyRows then some xs else none
        | .pap g _ _ xs => if Hpl.Prim.base g == ``atRows then some xs else none
        | _ => catchall% none) | continue
      let _ :: rows :: _ := xs.reverse | throwError "missing arguments in {name}"
      unless t.key == .arrow .natTy .natTy && decl.keyMap[rows.var]? == some (.listOf row) do
        throwError "wrong shared input or result in {name}: {decl.keyMap[rows.var]?}, {t.key}"
      uses := uses.push rows.var
    unless uses.size == 2 && uses[0]? == uses[1]? do throwError "expected a shared list in {name}"
  let some d ← getMonoDecl? (Hpl.Prim.redArg ``grouped) | throwError "missing grouped"
  let (decl, _, _) ← viaRef reg (importDecl { cx := ImportCx.ofEnv {} (← getEnv) } · d)
  let mut seed := none
  let mut loop := none
  for (v, t, _, e) in decl.body.letList do
    if let .prim `List.filterTR.loop._redArg [_, _, xs] := e then seed := some xs.var
    if let .prim `List.flatMapMTR.loop._redArg [_, _, _, xs] := e then
      unless seed == some xs.var && decl.keyMap[xs.var]? == some (.listOf .anyTy) do
        throwError "wrong shared filter and flatMapM seed: {decl.keyMap[xs.var]?}"
      unless t.key == .arrow (.const ``lcVoid) .anyTy do throwError "lost IO application: {t.key}"
      loop := some v
  unless decl.body.letList.any (fun (_, _, _, e) => match e with
    | .ap f [_] => loop == some f.var
    | _ => catchall% false) do throwError "missing overapplied loop"

end SharedApplication

namespace ProjectedMap

structure Payload (α : Type) where
  label : String
  value : α

@[noinline] def select (xs : Array (Nat × Payload (Sample × Bool))) := xs.map (·.2.value.2)
@[noinline] def selectOpaque (xs : Array (Nat × Payload (Sample × α))) := xs.map (·.2.value.2)

#eval show CoreM Unit from do
  let roots := #[``select, ``selectOpaque]
  let ms := (← localMonos).filter fun d => roots.any fun g => Hpl.Prim.base d.name == g || Hpl.Prim.hostedIn g d.name
  let reg ← IO.mkRef ({} : ImportTables)
  let arr (k : Hpl.Ty.Lean) := Hpl.Ty.Lean.app ``Array [] [k]
  for ds in [ms, ms.reverse] do
    let keys ← Hpl.MapLoop.keyTypes ds
    let (sh, rs) ← Hpl.Shape.infer ds roots
    let mut outputs := #[]
    for d in ds do
      let k := keys.getD d.name {}
      if k.reads.isEmpty then continue
      let elem := if Hpl.Prim.hostedIn ``select d.name then Hpl.Ty.Lean.boolTy else .anyTy
      let pair := Hpl.Ty.Lean.app ``Prod [] [.const ``Sample, elem]
      let payload := Hpl.Ty.Lean.app ``Payload [] [pair]
      let row := Hpl.Ty.Lean.app ``Prod [] [.natTy, payload]
      for refine in [{}, sh.getD d.name {}] do
        let (decl, _, _) ← viaRef reg (importDecl { cx := ImportCx.ofEnv {} (← getEnv) } · d (refine := refine) (rret := rs[d.name]?) (types := k))
        let mut path := #[]
        for (_, t, _, e) in decl.body.letList do
          let .proj (.obj 1) x := e | continue
          path := path.push (decl.keyMap[x.var]?, t.key)
        unless path == #[(some row, payload), (some payload, pair), (some pair, elem)] && decl.ret.key == arr elem do
          throwError "wrong projected map path in {d.name}: {repr path} returning {decl.ret.key}"
      outputs := outputs.push elem
    unless outputs.contains .boolTy && outputs.contains .anyTy do throwError "missing projected map"

#eval show CoreM Unit from do
  let x : FVarId := ⟨`owner⟩
  let y : FVarId := ⟨`field⟩
  let b := mkConst ``Bool
  let read (owner mono : Lean.Expr) := do
    let l : LetDecl .pure := { fvarId := y, binderName := `field, type := mono, value := .proj ``Payload 1 x }
    Hpl.MapLoop.foldFields (.let l (.return y)) (fun _ v => if v == x then some owner else none)
      (fun _ v f => some (v, f)) none
  let payload := mkApp (mkConst ``Payload) b
  unless (← read payload anyExpr) == some (y, b) do throwError "missing direct projection"
  if (← read payload (mkConst ``Nat)).isSome || (← read (mkApp (mkConst ``Array) b) anyExpr).isSome then
    throwError "accepted an incompatible field or owner"

end ProjectedMap

#guard Id.run do
  let t := Hpl.Place.TL.nat.setWant (some .u64)
  let d : Hpl.Decl := {
    name := `f, formals := [{ x := 0, tl := t }], ret := .nat
    body := .jp 0 [(1, t)] {} (.let 2 t false (.proj (.obj 0) 1) <|
      .let 3 t false (.call `g [2, 2]) <| .ret 3) <|
      .cases 0 [(0, .let 4 t false (.ctor 0 0 0 0 []) (.jmp 0 [4])),
                (1, .let 5 t false (.pap `h "h" 2 [0]) (.jmp 0 [5]))]
        (some (.let 6 t false (.prim `p [0]) (.let 7 t false (.call `g [6, 0]) (.jmp 0 [7])))) }
  let ix := CloneSites.of d
  return ix.wants == d.wants && ix.projs[2]? == some 1 && ix.nullaries[4]? == some .ctor &&
    ix.calls.toList == callSites d.body && ix.prims.toList == primCalls d.body &&
    ix.paps.toList.map Prod.snd == papSites d.body && ix.paps[0]?.map Prod.fst == some 5
