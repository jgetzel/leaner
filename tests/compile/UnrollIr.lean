import Leaner.Annot.Expect
import Hpl.Back.EmitC.Code

open Hpl

@[expect elab]
def uniform := EmitC.Gen.uniformUpdates [(0, .usize), (1, .internal), (2, .usize)]

#guard uniform [[3, 1, 4]]
#guard uniform [[3, 1, 4], [5, 1, 6]]
#guard !uniform [[3, 1, 4], [5, 7, 6]]
#guard !uniform [[3, 1, 4], [5, 1, 6], [0, 7, 6]]
#guard !uniform [[3, 1, 2], [0, 1, 3]]
#guard !uniform []
