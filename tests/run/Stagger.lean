@[extern "stagger_probe"] opaque probe (u : Unit) : UInt64

def main : IO Unit := IO.println s!"{probe ()}"
