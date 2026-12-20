module
public import Leaner.Annot
import Leaner.Annot.NoAlloc
public import Leaner.Annot.CLayout

public section

@[c_layout] structure Osc where
  phase : Float32
  step : Float32

@[noinline, nonblocking] partial def fill (o : Osc) (gain : Float32) (out : unique (Array Float32)) (i : Nat) : Osc × unique (Array Float32) :=
  if h : i < out.size then
    let p := o.phase + o.step
    let p := if p ≥ 1.0 then p - 2.0 else p
    fill { o with phase := p } gain (out.set i (p * gain) h) (i + 1)
  else (o, out)

@[noinline, nonblocking, c_callback audio_cb]
def audio (o : Osc) (gain : Float32) (out : unique (Array Float32)) : Osc × unique (Array Float32) :=
  fill o gain out 0

@[noinline, nonblocking, c_callback mix_cb]
def mix (a b : Float32) (t : Float32) : Float32 := a + (b - a) * t

@[noinline, c_callback grow_cb]
def grow (n : UInt32) (out : Array Float32) : UInt32 × Array Float32 :=
  let extra := (List.range 3).toArray.map (·.toFloat.toFloat32)
  (n + 1, (out.extract 0 (out.size - 1)).push extra.size.toFloat.toFloat32 ++ #[])

@[noinline, c_callback decay_cb]
partial def decay (n : UInt32) (k : UInt32) (os : Array Osc) : UInt32 × Array Osc :=
  if k == 0 then (n, os) else
    let os := os.toList.toArray
    let os := if h : 0 < os.size then os.set 0 { os[0] with phase := os[0].phase + os[0].step } else os
    decay (n + 1) (k - 1) os

@[c_layout] structure Note where
  pitch : Float32
  len : UInt32

partial def sumNotes (ns : Array Note) (i : Nat) (k : UInt32) (s : Float32) : UInt32 × Float32 :=
  if h : i < ns.size then sumNotes ns (i + 1) (k + 1) (s + ns[i].pitch * ns[i].len.toFloat32) else (k, s)

partial def put (x : Float32) (out : Array Float32) (i : Nat) : Array Float32 :=
  if h : i < out.size then put x (out.set i x h) (i + 1) else out

@[noinline, nonblocking, c_callback synth_cb]
def synth (n : UInt32) (gain : shared Float32) (notes : Leaner.Ring 4 Note) (out : unique (Array Float32)) : UInt32 × unique (Array Float32) :=
  let (k, s) := sumNotes notes 0 0 0.0
  (n + k, put (gain + s) out 0)

@[noinline, nonblocking, c_callback ray_cb "void(void* out, unsigned int frames)" 2]
def ray (o : Osc) (out : unique (Array Float32)) : Osc × unique (Array Float32) := fill o 0.5 out 0

@[noinline, nonblocking, c_callback ma_cb "void(void* dev, float* out, const void* in, uint32_t frames)"]
def maProc (o : Osc) (out : unique (Array Float32)) : Osc × unique (Array Float32) := fill o 0.25 out 0

@[noinline, nonblocking, c_callback lsynth_cb "void(void* out, unsigned int frames)"]
def lsynth (n : UInt32) (gain : shared Float32) (notes : Leaner.Ring 4 Note) (out : unique (Array Float32)) : UInt32 × unique (Array Float32) :=
  synth n gain notes out

@[extern "lsynth_cb_new_lean", c_ffi lsynth_cb_new] opaque lsynthNew (n : UInt32) (cap : USize) : IO Bool
@[extern "lsynth_cb_free_lean", c_ffi lsynth_cb_free] opaque lsynthFree (u : Unit) : IO Unit
@[extern "lsynth_cb_fn_lean", c_ffi lsynth_cb_fn] opaque lsynthFn (u : Unit) : IO (Leaner.CFn "void(void*, unsigned int)")
@[extern "lsynth_cb_set_gain_lean", c_ffi lsynth_cb_set_gain] opaque lsynthGain (g : Float32) : IO Unit
@[extern "lsynth_cb_push_notes_lean", c_ffi lsynth_cb_push_notes] opaque lsynthPush (e : Note) : IO Bool
@[extern "run_lsynth_lean", c_ffi run_lsynth] opaque runLsynth (cb : Leaner.CFn "void(void*, unsigned int)") : IO UInt64

@[extern "ray_cb_new_lean", c_ffi ray_cb_new] opaque rayNew (o : Osc) (cap : USize) : IO Bool
@[extern "ray_cb_free_lean", c_ffi ray_cb_free] opaque rayFree (u : Unit) : IO Unit
@[extern "ray_cb_fn_lean", c_ffi ray_cb_fn] opaque rayFn (u : Unit) : IO (Leaner.CFn "void(void*, unsigned int)")
@[extern "ma_cb_new_lean", c_ffi ma_cb_new] opaque maNew (o : Osc) (cap : USize) : IO Bool
@[extern "ma_cb_free_lean", c_ffi ma_cb_free] opaque maFree (u : Unit) : IO Unit
@[extern "ma_cb_fn_lean", c_ffi ma_cb_fn] opaque maFn (u : Unit) : IO (Leaner.CFn "void(void*, float*, const void*, uint32_t)")
@[extern "run_ray_lean", c_ffi run_ray] opaque runRay (cb : Leaner.CFn "void(void*, unsigned int)") (iters : UInt64) : IO UInt64
@[extern "run_ma_lean", c_ffi run_ma] opaque runMa (cb : Leaner.CFn "void(void*, float*, const void*, uint32_t)") : IO UInt64
@[extern "lib_allocs_lean", c_ffi lib_allocs] opaque libAllocs (u : Unit) : IO UInt64

@[extern "run_audio_lean", c_ffi run_audio] opaque runAudio (iters : UInt64) (n : USize) : IO UInt64
@[extern "run_allocs_lean", c_ffi run_allocs] opaque runAllocs (u : Unit) : IO UInt64
@[extern "run_mix_lean", c_ffi run_mix] opaque runMix (u : Unit) : IO UInt32
@[extern "run_grow_lean", c_ffi run_grow] opaque runGrow (u : Unit) : IO UInt64
@[extern "run_decay_lean", c_ffi run_decay] opaque runDecay (u : Unit) : IO UInt64
@[extern "run_ports_lean", c_ffi run_ports] opaque runPorts (notes : UInt32) : IO UInt64
@[extern "run_port_allocs_lean", c_ffi run_port_allocs] opaque runPortAllocs (u : Unit) : IO UInt64

def main (args : List String) : IO Unit := do
  let iters := (args.head?.bind String.toNat?).getD 1000000
  IO.println s!"audio {← runAudio iters.toUInt64 64}"
  IO.eprintln s!"rt-allocs {← runAllocs ()}"
  IO.println s!"mix {← runMix ()}"
  IO.println s!"grow {← runGrow ()}"
  let (n, os) := decay 0 5 #[{ phase := 0.0, step := 0.25 }]
  IO.println s!"decay {← runDecay ()} {n} {os.foldl (fun a o => a + o.phase) 0.0}"
  IO.println s!"ports {← runPorts 1000}"
  IO.eprintln s!"port-allocs {← runPortAllocs ()}"
  IO.println s!"lib-none {← runRay (← rayFn ()) 1}"
  let a ← rayNew { phase := 0.0, step := 0.001 } 128
  let b ← rayNew { phase := 0.5, step := 0.5 } 128
  IO.println s!"lib-new {a} {b}"
  IO.println s!"lib-ray {← runRay (← rayFn ()) iters.toUInt64}"
  IO.eprintln s!"rt-allocs lib {← libAllocs ()}"
  rayFree ()
  IO.println s!"lib-freed {← runRay (← rayFn ()) 1}"
  let _ ← maNew { phase := 0.0, step := 0.01 } 64
  IO.println s!"lib-ma {← runMa (← maFn ())}"
  maFree ()
  let p0 ← lsynthPush { pitch := 1.0, len := 1 }
  let _ ← lsynthNew 0 8
  lsynthGain 3.0
  let ps ← [(2.0, 2), (1.0, 5), (3.0, 1), (4.0, 1), (9.0, 9)].mapM fun (p, l) => lsynthPush { pitch := p, len := l }
  IO.println s!"lib-ports {p0} {ps} {← runLsynth (← lsynthFn ())}"
  lsynthFree ()

end
