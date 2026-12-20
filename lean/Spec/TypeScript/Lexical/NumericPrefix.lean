import Spec.TypeScript.Lexical.DecimalPrefix
import Spec.TypeScript.Lexical.IntegerPrefix
import Spec.TypeScript.Lexical.NumericLiteral

namespace Spec.TypeScript

variable {src : Source} {pos cut : Nat} {n : NumericLiteral}

private theorem suffix_le (src : Source) (pos : Nat) : pos ≤ (bigintSuffix src pos).1 := by
  unfold bigintSuffix
  split
  · exact Nat.le_refl _
  next stop h =>
    simp [(matchBytes_bounds h).1]

private theorem suffix_take (src : Source) (hc : pos < cut) :
    bigintSuffix (src.take cut) pos = bigintSuffix src pos := by
  unfold bigintSuffix
  rw [match_single_take src hc]

theorem numericLiteral_take {result : Option NumericLiteral}
    (h : numericLiteral src pos = .ok (some n)) (hc : n.stop < cut)
    (ht : numericLiteral (src.take cut) pos = .ok result) : result = some n := by
  rcases numericLiteral_iff.mp h with ⟨radix, run, hr, rfl⟩ | ⟨hp, body, hb, rfl, _⟩
  · obtain ⟨hp, hd⟩ := prefixedInteger_iff.mp hr
    have hl := Nat.lt_of_le_of_lt (suffix_le src run.stop) hc
    have hi := integerPrefix_take hp (Nat.lt_trans (digits_progress hd).1 hl)
    have hh := requiredDigits_iff.mpr (digits_take hd hl)
    simp [numericLiteral, hi, hh, prefixedNumber, suffix_take src hl] at ht
    exact ht.symm
  · have hl : body.stop < cut := by
      unfold decimalNumber at hc
      dsimp only at hc
      split at hc
      · exact hc
      · exact Nat.lt_of_le_of_lt (suffix_le src body.stop) hc
    have he : decimalNumber (src.take cut) body = decimalNumber src body := by
      simp only [decimalNumber, suffix_take src hl]
    simp only [numericLiteral, integerPrefix_none_take hp cut, decimalBody_take hb hl, he] at ht
    split at ht <;> cases ht
    rfl

theorem numericLiteral_longest {pre : Source} {other : NumericLiteral}
    (h : numericLiteral src pos = .ok (some n)) (hp : pre <+: src)
    (ho : numericLiteral pre pos = .ok (some other)) : other.stop ≤ n.stop := by
  by_cases hc : n.stop < pre.length
  · have he : src.take pre.length = pre := by
      obtain ⟨rest, rfl⟩ := hp
      exact List.take_left
    have ht := numericLiteral_take h hc (result := some other) (by rwa [he])
    simp [Option.some.inj ht]
  · exact Nat.le_trans (numericLiteral_progress ho).2 (Nat.le_of_not_gt hc)

end Spec.TypeScript
