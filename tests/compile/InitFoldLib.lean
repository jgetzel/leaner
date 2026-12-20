initialize cfgK : Nat ← pure 42

@[noinline] def scaled (k : Nat) : Nat := cfgK * k + 1

def libTot : Nat := cfgK * 2 + 1

def viaImplImpl (k : Nat) : Nat := cfgK + k
@[implemented_by viaImplImpl] def viaImpl (k : Nat) : Nat := k

def cfgDInit : IO Nat := pure 42
@[init cfgDInit] def cfgD : Nat := 0

@[noinline] def scaledD (k : Nat) : Nat := cfgD * k + 1

def libTotD : Nat := cfgD * 2 + 1

def cfgEInit : IO Nat := pure 42
@[noinline] def cfgE : Nat := 0
attribute [init cfgEInit] cfgE

@[noinline] def scaledE (k : Nat) : Nat := cfgE * k + 1

def libTotE : Nat := cfgE * 2 + 1
