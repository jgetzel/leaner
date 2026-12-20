module

public meta import Leaner.Annot.Ext

public meta section

open Lean

meta initialize noAllocAttr.registerAttr `no_alloc "the function allocates no heap memory; frees and reference counts are allowed (hpl)"

meta initialize nonblockingAttr.registerAttr `nonblocking "it and every function of the module it reaches allocate nothing, free nothing, touch no reference count, call no unchecked code (hpl)"

meta initialize coldAttr.registerAttr `cold "rarely runs: an @[no_alloc] region does not enter it, and leaner --report lists each call from one (hpl)"
