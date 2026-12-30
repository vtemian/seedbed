import Spec.CSS.Scan

namespace Spec.CSS

def tokensFrom (src : Source) (p : Nat) : List Token :=
  let t := scan src p
  if _h : p < src.length ∧ p < t.stop then t :: tokensFrom src t.stop
  else [eof src.length]
termination_by src.length - p
decreasing_by exact Nat.sub_lt_sub_left _h.1 _h.2

def tokenize (src : Source) : List Token := tokensFrom src 0

example : tokenize [] = [eof 0] := by decide +kernel
example : tokenize [0xEF, 0xBB, 0xBF, 13, 10, 47, 42] =
    [⟨.bom, 0, 3⟩, ⟨.whitespace, 3, 5⟩, ⟨.comment, 5, 7⟩, eof 7] := by decide +kernel
example : tokenize [0, 255, 58, 45, 50, 37] =
    [⟨.ident, 0, 2⟩, ⟨.colon, 2, 3⟩, ⟨.percentage, 3, 6⟩, eof 6] := by decide +kernel
example : tokenize [34, 120, 10, 64, 49] =
    [⟨.badString, 0, 2⟩, ⟨.whitespace, 2, 3⟩, ⟨.delim, 3, 4⟩, ⟨.number, 4, 5⟩, eof 5] :=
  by decide +kernel

end Spec.CSS
