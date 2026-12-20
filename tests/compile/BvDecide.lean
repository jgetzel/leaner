import Std.Tactic.BVDecide
theorem bvx (x y : BitVec 8) : x &&& y = y &&& x := by bv_decide
def main : IO Unit := IO.println "ok"
