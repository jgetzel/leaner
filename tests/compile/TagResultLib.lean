namespace TagResult

structure Packet where
  bytes : Array UInt32
  number : Nat

inductive Reply where
  | empty
  | data (packet : Packet)
  | expired

inductive Shelf (α : Type) where
  | off
  | ready (keys : Array α) (rows : Array Packet)

@[noinline] def lookup (store : Shelf UInt32) (key fuel : Nat) : Reply :=
  visit 0 fuel
where
  visit (i : Nat) : Nat → Reply
    | 0 => .expired
    | n + 1 =>
      if i < key then visit (i + 1) n else
      match store with
      | .off => .empty
      | .ready keys rows => if keys.getD i 0 != i.toUInt32 then .empty else match rows[i]? with
        | none => .empty
        | some p => .data p

end TagResult
