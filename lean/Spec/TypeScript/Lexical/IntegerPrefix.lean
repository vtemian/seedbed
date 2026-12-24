import Spec.TypeScript.Lexical.PrefixedInteger

namespace Spec.TypeScript

variable {src : Source} {pos cut start : Nat} {radix : Radix}

private theorem integerPrefix_take_iff :
    integerPrefix (src.take cut) pos = some (radix, start) ↔
      integerPrefix src pos = some (radix, start) ∧ start < cut := by
  rw [integerPrefix_iff, integerPrefix_iff, List.length_take, Nat.lt_min,
    List.getElem?_take, List.getElem?_take]
  grind

theorem integerPrefix_take (h : integerPrefix src pos = some (radix, start)) (hc : start < cut) :
    integerPrefix (src.take cut) pos = some (radix, start) :=
  integerPrefix_take_iff.mpr ⟨h, hc⟩

theorem integerPrefix_none_take (h : integerPrefix src pos = none) (cut : Nat) :
    integerPrefix (src.take cut) pos = none := by
  cases he : integerPrefix (src.take cut) pos with
  | none => rfl
  | some pair =>
    obtain ⟨radix, start⟩ := pair
    simp [integerPrefix_take_iff, h] at he

end Spec.TypeScript
