import Spec.TypeScript.Lexical.DigitRun

namespace Spec.TypeScript

variable {src : Source} {pos cut : Nat} {radix : Radix} {run : DigitRun}

theorem match_single_take {b : Nat} (src : Source) {pos cut : Nat} (h : pos < cut) :
    matchBytes (src.take cut) pos [b] = matchBytes src pos [b] := by
  simp [matchBytes, readByte, List.getElem?_take_of_lt h]

private theorem boundary_take (h : DigitBoundary radix src) (cut : Nat) :
    DigitBoundary radix (src.take cut) := by
  cases src <;> cases cut <;> first | exact h | trivial

theorem digits_none_take (h : digits src pos radix = .ok none) (cut : Nat) :
    digits (src.take cut) pos radix = .ok none := by
  rw [digits_none_iff, List.drop_take]
  exact boundary_take (digits_none_iff.mp h) _

theorem digits_take (h : digits src pos radix = .ok (some run)) (hc : run.stop < cut) :
    digits (src.take cut) pos radix = .ok (some run) := by
  obtain ⟨used, rest, he, hu, hr, hp, hs⟩ := digits_ok h
  have hl : used.length ≤ cut - pos := by grind
  have eq : (src.take cut).drop pos = used ++ rest.take (cut - pos - used.length) := by
    rw [List.drop_take, he, List.take_append, List.take_of_length_le hl]
  have hr' := hu.read (boundary_take hr _) eq
  cases run
  simp only at hp hs
  subst_vars
  exact hr'

end Spec.TypeScript
