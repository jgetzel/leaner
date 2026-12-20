namespace CallbackFold

inductive Node where
  | leaf (keys : Array UInt64) (rows : Array ByteArray)
  | branch (children : Array Nat)
  | singleton (key : UInt64) (row : ByteArray)
  | sequence (keys : Array UInt64) (row : ByteArray)
  | empty
  deriving Inhabited

structure Page where
  nodes : Array Node
  marks : Array UInt32

def foldPage (p : Page) (init : β) (f : β → UInt64 → ByteArray → β) : β :=
  go 0 init 128
where
  go (i : Nat) (acc : β) : Nat → β
    | 0 => acc
    | n+1 => match p.nodes.getD i .empty with
      | .leaf keys rows => keys.size.fold (fun j h a => f a keys[j] (rows.getD j ByteArray.empty)) acc
      | .branch kids => kids.foldl (fun a k => go k a n) acc
      | .singleton k r => f acc k r
      | .sequence ks r => ks.foldl (fun a k => f a k r) acc
      | .empty => acc

end CallbackFold
