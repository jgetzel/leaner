import Leaner.Annot.Expect
import Hpl.Front.Fresh
open Gear
open Hpl

@[expect elab]
def fastTag : Made := .fast

#guard (Made.clo 12).tag == "_hpl_c12"
#guard (Made.flat 3).tag == "_hpl_f3"
#guard Made.fast.tag == "_hpl_fast"
#guard (Made.job 1).tag == "_hpl_j1"
#guard !(Made.other "foo").isHpl
#guard (Made.other "_hpl_pr1_2").isHpl
#guard (Made.other "_hpl_k").name (Made.fast.name `X) == `X._hpl_fast._hpl_k
