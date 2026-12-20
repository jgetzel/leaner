module

import Leaner.Annot.Expect
meta import Gear.Cache

meta section

open Gear.Cache

@[expect elab]
def key : ByteArray := ⟨#[0, 255]⟩

def value : ByteArray := ⟨#[17]⟩
def zero : ByteArray := ⟨#[0, 0, 0, 0, 0, 0, 0, 0]⟩
def keyed : ByteArray := ⟨#[2, 0, 0, 0, 0, 0, 0, 0, 0, 255, 17]⟩
def first : ByteArray := ⟨#[8, 0, 0, 0, 0, 0, 0, 0]⟩ ++ zero
def last : ByteArray := ⟨#[11, 0, 0, 0, 0, 0, 0, 0]⟩ ++ keyed
def pairs : Array (ByteArray × ByteArray) := #[(.empty, .empty), (key, value)]

#guard parts pairs == first ++ last
#guard unpair keyed == some (key, value)
#guard hit? key keyed == some value
#guard hit? ⟨#[0, 254]⟩ keyed == none
#guard hit? ⟨#[0]⟩ keyed == none
#guard (items (first ++ zero ++ last)).filterMap unpair == pairs

def rejects (k b : ByteArray) : Bool :=
  (hit? k b).isNone && (unpair b).isNone && items (first ++ b) #[value] == #[value, zero]

def rejectsPrefixes (k b : ByteArray) : Bool :=
  (List.range b.size).all fun i => rejects k (b.extract 0 i)

#guard rejectsPrefixes .empty zero
#guard rejectsPrefixes zero first
#guard rejectsPrefixes keyed last
#guard rejects .empty ⟨#[255, 255, 255, 255, 255, 255, 255, 255]⟩

def wide : ByteArray := ⟨Array.replicate 256 3⟩
def record : ByteArray := ⟨#[0, 1, 0, 0, 0, 0, 0, 0]⟩ ++ wide
def nested : ByteArray := record ++ zero ++ keyed

#guard rejectsPrefixes wide record
#guard items (first ++ record ++ last) #[value] == #[value, zero, wide, keyed]
#guard entry2 wide .empty key value == nested
#guard hit2? wide (fun r => r ++ key) nested == some value
#guard hit2? wide (fun _ => value) nested == none
#guard (List.range (nested.size - 1)).all fun i =>
  (hit2? wide (fun _ => key) (nested.extract 0 i)).isNone
#guard hit2? wide (fun _ => key) (nested.extract 0 (nested.size - 1)) == some .empty
