import tests.run.ProjWriteLib

def step (l : PwLog) (i : Nat) : PwLog := l.write i (i * 7).toUInt32
