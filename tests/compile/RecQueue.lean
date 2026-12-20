import Leaner.Annot.Expect
import Std.Data.TreeMap

inductive RecQueue (dirs : Array Bool) where
  | fifo (rows : Array Nat) (next : Nat)
  | ordered (rows : Std.TreeMap (Nat × Nat) Nat (fun a b => (if dirs.size == 0 then compare a.1 b.1 else compare b.1 a.1).then (compare a.2 b.2))) (seq : Nat)

def RecQueue.push {dirs} : RecQueue dirs → Nat → Nat → RecQueue dirs
  | .fifo rows next, r, _ => .fifo (rows.push r) next
  | .ordered rows seq, r, keys => .ordered (rows.insert (keys, seq) r) (seq + 1)

def RecQueue.pop? {dirs} : RecQueue dirs → Option (Nat × RecQueue dirs)
  | .fifo rows next => rows[next]?.map fun r => (r, .fifo rows (next + 1))
  | .ordered rows seq => rows.minEntry?.map fun (k, r) => (r, .ordered (rows.erase k) seq)

def RecQueue.queued {dirs} : RecQueue dirs → Option Nat
  | .fifo rows _ => some rows.size
  | .ordered .. => none

def drain (dirs : Array Bool) (limit : Nat) (lim : Option Nat) : ExceptT String IO Nat := do
  let mut queue : RecQueue dirs := if dirs.isEmpty then .fifo #[] 0 else .ordered {} 0
  queue := queue.push 1 0
  let mut sum := 0
  let mut taken := 0
  for _ in [0:1000000000] do
    let some (row, rest) := queue.pop? | break
    queue := rest
    taken := taken + 1
    sum := sum + row
    if lim.any (fun l => queue.queued.any (l ≤ ·)) then continue
    for j in [0:2] do
      if row < limit && j == 0 then queue := queue.push (row + 1) j
  if sum == 0 then throw "empty"
  return sum

@[expect run,
  allocs hpl "40000" - hpl "20000" within 0]
def main (args : List String) : IO UInt32 := do
  let n := (args[0]? >>= String.toNat?).getD 1000
  match ← (drain #[] n none).run with
  | .ok s => IO.println s!"{s}"; return 0
  | .error e => IO.println e; return 1
