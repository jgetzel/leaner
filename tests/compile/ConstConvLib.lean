module

public section

structure P where
  words : Array UInt64

def P.zero : P := ⟨#[]⟩

def P.add (p q : P) : P :=
  ⟨(List.range q.words.size).foldl (fun a i => a.setIfInBounds i (a[i]! ^^^ q.words[i]!)) p.words⟩

def P.deg (p : P) : Nat := p.words.size

end
