import Leaner.Annot.Expect
structure P where
  x : Float32
  y : Float32
  deriving Inhabited

def mix (h : UInt64) (f : Float32) : UInt64 := (h ^^^ f.toBits.toUInt64) * 1099511628211

def mkPs (n : Nat) (s : Nat) : Array P := (Array.range n).map fun i => { x := (i + s).toUInt32.toFloat32, y := (i * 3 + s).toUInt32.toFloat32 }

def zipLib (as bs : Array P) (h : UInt64) : UInt64 :=
  (as.zip bs).foldl (fun h (p, c) => mix h (p.x + c.y)) h

def pairUp (as : Array α) (bs : Array β) : Array (α × β) :=
  let rec go (i : Nat) (acc : Array (α × β)) : Array (α × β) :=
    if h : i < as.size ∧ i < bs.size then go (i + 1) (acc.push (as[i], bs[i])) else acc
  termination_by as.size - i
  go 0 #[]

def zipUser (as bs : Array P) (h : UInt64) : UInt64 :=
  (pairUp as bs).foldl (fun h (p, c) => mix h (p.x + c.y)) h

def zipLoop (as bs : Array P) (h : UInt64) : UInt64 := Id.run do
  let mut h := h
  for i in [0:min as.size bs.size] do
    h := mix h (as[i]!.x + bs[i]!.y)
  return h

def keep (p : P) : Option Float32 := if p.x < p.y then some (p.y - p.x) else none

def fmLib (as : Array P) (h : UInt64) : UInt64 :=
  (as.filterMap keep).foldl mix h

def choose (f : α → Option β) (as : Array α) : Array β :=
  as.foldl (fun acc a => match f a with | some b => acc.push b | none => acc) #[]

def fmUser (as : Array P) (h : UInt64) : UInt64 :=
  (choose keep as).foldl mix h

def fmLoop (as : Array P) (h : UInt64) : UInt64 := Id.run do
  let mut h := h
  for p in as do
    if p.x < p.y then h := mix h (p.y - p.x)
  return h

def xs32 (r : UInt32) : UInt32 :=
  let r := r ^^^ (r <<< 13)
  let r := r ^^^ (r >>> 17)
  r ^^^ (r <<< 5)

def roll : StateM UInt32 UInt32 := modifyGet fun (r : UInt32) => (xs32 r, xs32 r)

def step (p : P) : StateM UInt32 (Option P) := do
  let r ← roll
  return if r % 16 == 0 then none else some { p with x := p.x + 1.0 }

def fmmLib (as : Array P) (s : UInt32) : Array P × UInt32 :=
  (as.filterMapM step).run s

def chooseM [Monad m] (f : α → m (Option β)) (as : Array α) : m (Array β) :=
  as.foldlM (fun acc a => do match ← f a with | some b => pure (acc.push b) | none => pure acc) #[]

def fmmUser (as : Array P) (s : UInt32) : Array P × UInt32 :=
  (chooseM step as).run s

def fmmLoop (as : Array P) (s : UInt32) : Array P × UInt32 := Id.run do
  let mut r := s
  let mut out : Array P := #[]
  for p in as do
    r := xs32 r
    if r % 16 != 0 then out := out.push { p with x := p.x + 1.0 }
  return (out, r)

def sumX (as : Array P) : UInt64 := as.foldl (fun h p => mix h p.x) 7

def apLib (as bs : Array P) (h : UInt64) : UInt64 :=
  (as.filterMap keep ++ bs.filterMap keep).foldl mix h

def joinA (as bs : Array α) : Array α := bs.foldl (fun acc b => acc.push b) as

def apUser (as bs : Array P) (h : UInt64) : UInt64 :=
  (joinA (choose keep as) (choose keep bs)).foldl mix h

def apLoop (as bs : Array P) (h : UInt64) : UInt64 := Id.run do
  let mut h := h
  for p in as do
    if p.x < p.y then h := mix h (p.y - p.x)
  for p in bs do
    if p.x < p.y then h := mix h (p.y - p.x)
  return h

def cellsOf (as : Array P) (w : Nat) : Array (Array P) :=
  (Array.range ((as.size + w - 1) / w)).map fun c => as.extract (c * w) (c * w + w)

def flLib (cs : Array (Array P)) (h : UInt64) : UInt64 :=
  (cs.flatMap (·.filterMap keep)).foldl mix h

def concatMapA (f : α → Array β) (as : Array α) : Array β := as.foldl (fun acc a => acc ++ f a) #[]

def flUser (cs : Array (Array P)) (h : UInt64) : UInt64 :=
  (concatMapA (choose keep) cs).foldl mix h

def flLoop (cs : Array (Array P)) (h : UInt64) : UInt64 := Id.run do
  let mut h := h
  for c in cs do
    for p in c do
      if p.x < p.y then h := mix h (p.y - p.x)
  return h

def modes : List String :=
  ["zipLib", "zipUser", "zipLoop", "fmLib", "fmUser", "fmLoop", "fmmLib", "fmmUser", "fmmLoop", "apLib", "apUser", "apLoop",
   "flLib", "flUser", "flLoop"]

@[expect exec args "none" "300" "3",
  exec args "zipLib" "300" "3",
  exec args "zipUser" "300" "3",
  exec args "zipLoop" "300" "3",
  exec args "fmLib" "300" "3",
  exec args "fmUser" "300" "3",
  exec args "fmLoop" "300" "3",
  exec args "fmmLib" "300" "3",
  exec args "fmmUser" "300" "3",
  exec args "fmmLoop" "300" "3",
  exec args "apLib" "300" "3",
  exec args "apUser" "300" "3",
  exec args "apLoop" "300" "3",
  exec args "flLib" "300" "3",
  exec args "flUser" "300" "3",
  exec args "flLoop" "300" "3",
  herr "^fuse\tzipLib\t.*\tfused\t" under "--explain",
  herr "^fuse\tzipUser\t.*\tfused\t" under "--explain",
  herr "^fuse\tfmLib\t.*\tfused\t" under "--explain",
  herr "^fuse\tfmUser\t.*\tfused\t" under "--explain",
  herr "^fuse\tapLib\t.*\tfused\t" under "--explain",
  herr "^fuse\tapUser\t.*\tfused\t" under "--explain",
  herr "^fuse\tflLib\t.*\tfused\t" under "--explain",
  herr "^fuse\tflUser\t.*\tfused\t" under "--explain"]
def main (args : List String) : IO Unit := do
  let mode := args[0]?.getD "none"
  let n := (args[1]? >>= String.toNat?).getD 1000
  let reps := (args[2]? >>= String.toNat?).getD 10
  let as := mkPs n 1
  let bs := mkPs n 2
  let cs := cellsOf as 8
  let run (f : Nat → UInt64) : UInt64 := (List.range reps).foldl (fun h k => h + f k) 0
  let r : UInt64 := match mode with
  | "zipLib" => run fun k => zipLib as bs k.toUInt64
  | "zipUser" => run fun k => zipUser as bs k.toUInt64
  | "zipLoop" => run fun k => zipLoop as bs k.toUInt64
  | "fmLib" => run fun k => fmLib as k.toUInt64
  | "fmUser" => run fun k => fmUser as k.toUInt64
  | "fmLoop" => run fun k => fmLoop as k.toUInt64
  | "fmmLib" => run fun k => let (a, s) := fmmLib as k.toUInt32; sumX a + s.toUInt64
  | "fmmUser" => run fun k => let (a, s) := fmmUser as k.toUInt32; sumX a + s.toUInt64
  | "fmmLoop" => run fun k => let (a, s) := fmmLoop as k.toUInt32; sumX a + s.toUInt64
  | "apLib" => run fun k => apLib as bs k.toUInt64
  | "apUser" => run fun k => apUser as bs k.toUInt64
  | "apLoop" => run fun k => apLoop as bs k.toUInt64
  | "flLib" => run fun k => flLib cs k.toUInt64
  | "flUser" => run fun k => flUser cs k.toUInt64
  | "flLoop" => run fun k => flLoop cs k.toUInt64
  | _ => 0
  IO.println s!"{mode} {r}"
