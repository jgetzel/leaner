module

public import Hpl.Spec.Flags
public import Gear.Layout

public section

namespace Hpl.Target

def all : List Target := Gear.Spell.all

def host : Target := .x86_64Linux

def Target.triple : Target → String
  | .x86_64Linux => "x86_64-unknown-linux-gnu"
  | .aarch64Linux => "aarch64-unknown-linux-gnu"
  | .armv7Linux => "armv7l-unknown-linux-gnueabihf"
  | .wasm32Wasi => "wasm32-unknown-wasip1"

inductive OS where
  | linux | wasi | windows | osx | emscripten
  deriving BEq

def Target.os : Target → OS
  | .x86_64Linux | .aarch64Linux | .armv7Linux => .linux
  | .wasm32Wasi => .wasi

def Target.platforms : Target → List String
  | .x86_64Linux | .aarch64Linux | .armv7Linux => ["linux", "fixed"]
  | .wasm32Wasi => ["wasi"]

def Target.layout : Target → Gear.Layout.Data
  | .x86_64Linux | .aarch64Linux => .lp64
  | .armv7Linux => .ilp32
  | .wasm32Wasi => { Gear.Layout.Data.ilp32 with maxAlign := 16, wide := true }

def Target.bits (t : Target) : Nat := t.layout.word * 8

def Target.aggRegs : Target → Nat
  | .x86_64Linux | .aarch64Linux => 2
  | .armv7Linux => 4
  | .wasm32Wasi => 0

def Target.regBytes (t : Target) : Nat := t.layout.word

inductive PlatformValue
  | nat (n : Nat)
  | flag (b : Bool)
  deriving BEq, Repr

def PlatformValue.toNat : PlatformValue → Nat
  | .nat n => n
  | .flag b => b.toNat

def tags (bits n : Nat) : Bool := n < bits

def toNatTagged (bits : Nat) (g : Lean.Name) : Bool :=
  [(``UInt8.toNat, 8), (``UInt16.toNat, 16), (``UInt32.toNat, 32)].any fun (f, n) => g == f && tags bits n

private def Target.smallMax (t : Target) : Nat := 2 ^ (t.bits - 1) - 1

def intWordKnobs : List Knob := [.int, .intrange]

def bakeWord : Nat := 64

def knobsOff (bits : Nat) : List Knob :=
  (if bits == 64 then [] else intWordKnobs) ++ (if bits == bakeWord then [] else [.consteval])

end Hpl.Target
