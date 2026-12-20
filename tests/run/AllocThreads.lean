@[extern "alloc_threads_test"] opaque allocThreads (x : UInt32) : UInt32

def main (args : List String) : IO UInt32 := do
  let r := allocThreads args.length.toUInt32
  if r == 0 then IO.println "ok" else IO.println s!"FAIL: check {r}"
  return r
