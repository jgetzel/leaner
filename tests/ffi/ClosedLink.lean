@[extern "cl_guarded"] opaque guarded (x : UInt32) : UInt32

def main : IO Unit := IO.println s!"guarded {guarded 41}"
