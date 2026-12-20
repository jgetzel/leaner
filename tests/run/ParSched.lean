@[extern "hpl_sched_main"] opaque schedMain (argc : UInt32) : UInt32

def main (args : List String) : IO UInt32 := pure (schedMain args.length.toUInt32)
