import Leaner.Annot.Expect

@[expect src "tests/compile/KeepLib.lean", samec under "-Z disable=dead"]
def carrier : Nat := 0
