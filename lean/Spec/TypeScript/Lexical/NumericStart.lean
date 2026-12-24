import Spec.TypeScript.Lexical.NumericLiteral

namespace Spec.TypeScript

variable {src : Source} {pos : Nat}

theorem decimalInteger_none_iff :
    decimalInteger src pos = .ok none ↔ src[pos]?.any Radix.decimal.accepts = false := by
  unfold decimalInteger readByte
  rw [← List.head?_drop]
  cases he : src.drop pos with
  | nil => simp
  | cons b bs =>
    by_cases hz : b = 48
    · have hd : Radix.decimal.accepts 48 = true := rfl
      simp [hz, hd]
      split <;> simp
    cases hd : Radix.decimal.accepts b <;>
      simp [hz, hd, digits_none_iff, he, DigitBoundary]

theorem dotFraction_none_iff :
    dotFraction src pos = .ok none ↔
      src[pos]? ≠ some 46 ∨ src[pos + 1]?.any Radix.decimal.accepts = false := by
  cases he : src[pos]? with
  | none => simp [dotFraction, matchBytes, readByte, he]
  | some b =>
    by_cases hd : b = 46
    · cases hn : src[pos + 1]?.any Radix.decimal.accepts <;>
        simp [dotFraction, matchBytes, readByte, he, hd, hn]
      split
      · simp
      next r _ => cases withExponent src r true <;> simp [Except.map]
    · simp [dotFraction, matchBytes, readByte, he, hd]

theorem decimalBody_none_iff :
    decimalBody src pos = .ok none ↔ src[pos]?.any Radix.decimal.accepts = false ∧
      (src[pos]? ≠ some 46 ∨ src[pos + 1]?.any Radix.decimal.accepts = false) := by
  unfold decimalBody
  split
  next legacy hl =>
    unfold legacyInteger at hl
    split at hl
    next b bs he =>
      have hd : Radix.decimal.accepts 48 = true := rfl
      simp [← List.head?_drop, he, hd]
    · contradiction
  · rw [← decimalInteger_none_iff, ← dotFraction_none_iff]
    split
    · simp_all
    · simp_all
    next r hr => cases decimalTail src r <;> simp [hr, Except.map]

theorem numericLiteral_none_iff :
    numericLiteral src pos = .ok none ↔ src[pos]?.any Radix.decimal.accepts = false ∧
      (src[pos]? ≠ some 46 ∨ src[pos + 1]?.any Radix.decimal.accepts = false) := by
  unfold numericLiteral
  split
  next radix start hp =>
    have hd : Radix.decimal.accepts 48 = true := rfl
    cases requiredDigits src start radix <;> simp [(integerPrefix_iff.mp hp).1, hd]
  · rw [← decimalBody_none_iff]
    split
    · simp_all
    · simp_all
    · dsimp only
      split <;> simp_all

end Spec.TypeScript
