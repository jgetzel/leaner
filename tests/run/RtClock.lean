import Leaner.Annot.Expect
import Std.Time.DateTime.Timestamp

@[expect run]
def main : IO Unit := do
  let stamp ← Std.Time.Timestamp.now
  IO.println (decide (0 < stamp.toMillisecondsSinceUnixEpoch.val))
