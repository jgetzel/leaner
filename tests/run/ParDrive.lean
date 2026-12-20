import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

def dj : List String := ["joinMobs", "joinMapped", "joinFrames", "joinTree", "joinChain"]

def parCases : List (String × String) :=
  let maps := ["scale", "affine", "shared", "lookup", "entStep", "entShared", "entLoop", "frozenItems", "frozenMap", "joinNested"]
  let rows := ["matmul", "ragged", "nested"]
  let joins := ["joinMaps", "joinRead", "joinSame", "joinCap", "joinTup", "joinLoop", "joinPanic", "joinTwoTup", "joinStructOwn", "joinRec", "joinHoist", "joinMerge"] ++ dj
  maps.map (·, "map") ++ rows.map (·, "rows") ++ joins.map (·, "join")

def declArgs (xs : List String) : Array String := (xs.flatMap fun x => ["--decl", x]).toArray

@[expect script "{dir}", msg "^ok: Par: "]
def main (args : List String) : IO UInt32 := finish "Par" do
  let pd := parCases.map (·.1)
  let d ← fresh args.head!
  let b ← exec "lake" #["-q", "build", "LeanerPar"]
  must (b.code == 0) s!"lake build LeanerPar\n{b.out}{b.err}"
  let lean := #["--runtime", "lean"]
  let par ← cc ".lake/build/ir/LeanerPar.c" #[] (some (d / "LeanerPar.o"))
  let (planes, planeBin) ← build d "planes" "tests/shared/ParPlanes.lean" (lean ++ #["--explain"]) #[par]
  must (has planes.text "soa\tArray (Point)\tplanes" && has planes.text "map\tparallel") "ParPlanes did not select a planar parallel map"
  for th in [1, 2, 3] do
    let res ← run planeBin [] #[("HPL_THREADS", some (toString th))]
    must (res.code == 0 && res.out == "(406, (410, 410))\n(406, (410, 410))\n")
      s!"ParPlanes lost fields at HPL_THREADS={th}\n{res.out}{res.err}"
    let big ← run planeBin ["65536"] #[("HPL_THREADS", some (toString th))]
    must (big.code == 0 && big.out == "(2154004480, (2154070016, 2154070016))\n(2154004480, (2154070016, 2154070016))\n")
      s!"ParPlanes lost fields on a large input at HPL_THREADS={th}\n{big.out}{big.err}"
  let views := "tests/shared/ParViews.lean"
  let vc := d / "views-ref.c"
  discard <| ok (← exec "lean" #["-c", vc.toString, views]) "lean ParViews"
  linkOk #[← cc vc #["-O1"]] (d / "views-ref") #[par.toString]
  let original ← runRaw d "views-ref" (d / "views-ref")
  must (original.code == 0) "ParViews crashed under Lean"
  let vs := declArgs ["update", "point", "mapped", "grow", "previous", "nested", "nestedGrow"]
  let (vh, vb) ← build d "views" views (lean ++ vs ++ #["--explain", "-T", "certify"]) #[par]
  for f in ["update", "point", "mapped", "nested"] do
    must (← grepQ d s!"^fuse\t.*{f}.*\tHplPar.getRow\tHplPar.setRow\tin place\t" vh.text)
      s!"ParViews: row copies were not fused in {f}"
  must ((← grepN d "^fuse\t.*\tHplPar.getRow\tHplPar.setRow\tin place\t" vh.text) == 4)
    "ParViews: a growing row or a live old row was fused"
  must (← grepQ d "_hpl_view[0-9]" (← IO.FS.readFile vh.c))
    "ParViews: the nested row callback did not get a view worker"
  for th in [1, 2, 8] do
    let r ← runRaw d s!"views-t{th}" vb [] #[("HPL_THREADS", some (toString th))]
    sameRaw original r s!"ParViews at HPL_THREADS={th}"
  let rc := d / "ref.c"
  discard <| ok (← exec "lean" #["-c", rc.toString, "tests/run/Par.lean"]) "lean Par"
  linkOk #[← cc rc #["-O1"]] (d / "ref") #[par.toString]
  let ref ← runRaw d "ref" (d / "ref")
  must (ref.code == 0) s!"tests/run/Par.lean under Lean crashed ({ref.code})\n{ref.etext}"
  let (h, bin) ← build d "hpl" "tests/run/Par.lean" (lean ++ declArgs pd ++ #["--explain"]) #[par]
  let hc ← IO.FS.readFile h.c
  emittedOnce "Par" hc pd
  for th in [1, 2, 3, 8, 64] do
    let r ← runRaw d s!"t{th}" bin [] #[("HPL_THREADS", some (toString th))]
    sameRaw ref r s!"Par: output at HPL_THREADS={th}"
  let r1 ← runRaw d "stk" bin [] #[("LEAN_STACK_SIZE_KB", some "1024"), ("HPL_THREADS", some "2")]
  must (r1.code == 0 && r1.out == ref.out) "Par: output differs under a 1 MiB stack (the walk of joinChain's deep values)"
  let wbin := d / "w"
  linkOk #[← cc h.c #["-O1", "-DHPL_TEST_WALK_COUNT"] (some (d / "w.o"))] wbin #[par.toString]
  let checkWalk (tag : String) (args : List String) (expected : ByteArray) (copies : Nat) : IO Unit := do
    let wr ← runRaw d tag wbin args #[("HPL_THREADS", some "2")]
    let counts := (lns wr.etext).filter (has · "hpl-walk")
    must (wr.code == 0 && wr.out == expected && counts == [s!"hpl-walk copies={copies}"])
      s!"Par: {tag} expected {copies} copies, got {counts}, exit {wr.code}, same output={wr.out == expected}"
  let sharedCopies := (lns ref.text).foldl (fun n line =>
    if line.startsWith "joinSame " || line.startsWith "joinTwoTup " then n + 2
    else if line.startsWith "joinSame' " || line.startsWith "joinCap " then n + 1
    else n) 0
  checkWalk "w" [] ref.out sharedCopies
  let deep := (lns ref.text).filter fun line => dj.any fun f => line.startsWith (f ++ " ")
  must (dj.all fun f => deep.any (·.startsWith (f ++ " "))) "Par: missing deep joins under Lean"
  checkWalk "deep" ["deep"] (("\n".intercalate deep ++ "\n").toUTF8) 0
  let ex := h.text
  let n ← grepN d "^par\t.*\tparallel$" ex
  let nj ← grepN d "^par\t.*\tjoin\tparallel$" ex
  let mut miss : List String := []
  for j in dj do
    unless ← grepQ d s!"^join\tHplPar.join._at_.{j}.spec_0\tsplit\t.*\tdeep=ab$" ex do miss := miss ++ [j]
  let bad ← grepN d "^par\t.*\t(refused|serial)" ex
  let sites := (lns ex).filterMap fun l => match tabs l with
    | ["par", _, callee, kind, "parallel"] => some (callee, kind)
    | _ => none
  let defs := lns (joinFns hc)
  let drivers := defs.filterMap fun l =>
    let head := (l.takeWhile (· != '(')).toString
    if head.startsWith "static " && has head " hpl_par_" && l.endsWith "}" then some (head, l) else none
  for (f, kind) in parCases do
    must (sites.any fun (g, k) => k == kind && has g s!"._at_.{f}.spec_")
      s!"Par: no parallel {kind} for {f}"
    let ret := if kind == "join" then "static hpl_s" else "static lean_object*"
    must (drivers.any fun (head, _) => head.startsWith ret && has head s!"{f}_spec__")
      s!"Par: no C driver for {kind} in {f}"
  must (miss.isEmpty && (← grepQ d "entLoop.*_hpl_fast.*parallel$" ex) && (← grepQ d "joinLoop.*_hpl_fast.*\tjoin\tparallel$" ex) && bad == 0)
    s!"Par: {bad} refused or serial calls, missing fast loop, or deep joins not split with both own values deep ({miss})"
  let mut mainBin : Option FilePath := none
  for rt in ["lean", "leaner"] do
    let rf : Array String := if rt == "lean" then #[] else #["-Z", "allow-rt"]
    for sel in ["main", "all"] do
      let a := if sel == "main" then declArgs pd ++ #["--decl", "main"] else #[]
      let m ← hplOk d s!"m-{rt}-{sel}" "tests/run/Par.lean" (a ++ #["--runtime", rt] ++ rf ++ #["--explain"])
      if rt == "lean" && sel == "main" then
        let mb := d / "m"
        linkOk #[← cc m.c #["-O1"]] mb #[par.toString]
        mainBin := some mb
  for th in [1, 4] do
    let r ← runRaw d s!"m{th}" mainBin.get! [] #[("HPL_THREADS", some (toString th))]
    sameRaw ref r s!"Par: with main, output at HPL_THREADS={th}"
  let jc := "\n".intercalate (defs.filter fun l => has l "joinCap" && has l "hpl_par_")
  must (← grepQ d "lean_inc(_ref)?\\(x_0\\); (x_[0-9]* = |return )hpl_par_[A-Za-z0-9_]*joinCap[A-Za-z0-9_]*\\(x_0, x_0, x_1\\)" jc) "Par: joinCap's caller adds no reference for its argument passed owned and borrowed"
  let jd := drivers.filterMap fun (head, l) => if has head "joinCap_spec__" then some l else none
  must (!jd.isEmpty && jd.all (has · "x_1 = hpl_ensure_flat(x_1);")) "Par: the driver of joinCap does not copy its argument"
  let mu ← hpl d "mut" "tests/shared/ParReject.lean" #["--explain", "-T", "mutant-unique=elem"]
  refused mu (some "par.join.deep") [] "ParReject with element mutant" (line := fun l => has l "joinDeep")
  must ((← grepQ d "^par\t.*\tHplPar.join._at_.joinSetElem.spec_.*\tjoin\tparallel$" mu.text) &&
    !hasLine mu.text (fun l => has l "error[" && has l "joinSetElem"))
    s!"ParReject: the element mutant did not admit joinSetElem\n{mu.text}"
  let fr ← hplOk d "frz" "tests/run/Par.lean" #["--report", "--decl", "frozenItems"]
  discard <| hplOk d "own" "tests/run/Par.lean" #["--decl", "frozenItems", "--decl", "frozenMap", "-T", "check-own"]
  must ((← grepQ d " site LeanerPar.mapRange._at_.frozenItems.* dec " fr.text) && !(← grepQ d " site LeanerPar.mapRange._at_.frozenItems.* (inc|dec) .*origin=(proj|prim:Array|aop)" fr.text) && has hc "lean_array_get_borrowed") "Par: a count operation on a value read from a frozen cell (--report), or no borrowed element read"
  return s!"equal at HPL_THREADS=1,2,3,8,64; {n} parallel calls ({nj} joins); joinChain's walk under a 1 MiB stack; the walk copies no cell of the deep joins' values; the RC rule at a join; the element mutant caught"
