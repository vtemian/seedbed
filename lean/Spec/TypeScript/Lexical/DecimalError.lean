import Spec.TypeScript.Lexical.DecimalBody

namespace Spec.TypeScript

private theorem matchByte_at (src : Source) (pos b : Nat) :
    matchBytes src pos [b] = if src[pos]? = some b then some (pos + 1) else none := by
  cases h : src[pos]? <;> simp [matchBytes, readByte, h]

variable {src : Source} {pos : Nat} {e : Diagnostic}

theorem decimalInteger_error : decimalInteger src pos = .error e ↔
    (src[pos]? = some 48 ∧ src[pos + 1]? = some 95 ∧ e = ⟨.numericSeparator, pos + 1⟩) ∨
    ∃ b, src[pos]? = some b ∧ b ≠ 48 ∧ Radix.decimal.accepts b = true ∧
      digits src pos .decimal = .error e := by
  cases h : src[pos]? with
  | none => simp [decimalInteger, readByte, h]
  | some b =>
    by_cases hz : b = 48
    · subst b
      by_cases hs : src[pos + 1]? = some 95 <;>
        simp [decimalInteger, readByte, h, matchByte_at, hs]
      exact eq_comm
    · cases hd : Radix.decimal.accepts b <;> simp [decimalInteger, readByte, h, hz, hd]

theorem fraction_error : fraction src pos = .error e ↔
    src[pos]? = some 46 ∧ digits src (pos + 1) .decimal = .error e := by
  rw [fraction, matchByte_at]
  split
  · simp_all
  · split <;> simp_all

theorem exponent_error : exponent src pos = .error e ↔
    (src[pos]? = some 69 ∨ src[pos]? = some 101) ∧
      requiredDigits src (exponentSign src (pos + 1)).2 .decimal = .error e := by
  cases h : src[pos]? with
  | none => simp [exponent, readByte, h]
  | some b =>
    by_cases hs : b = 69 ∨ b = 101
    · cases hd : requiredDigits src (exponentSign src (pos + 1)).2 .decimal <;>
        simp [exponent, readByte, h, hs, hd]
    · simp [exponent, readByte, h, hs]

theorem withExponent_error {part : DigitRun} {dot : Bool} {e : Diagnostic} :
    withExponent src part dot = .error e ↔ exponent src part.stop = .error e := by
  unfold withExponent
  split <;> simp_all

theorem decimalTail_error {whole : DigitRun} : decimalTail src whole = .error e ↔
    fraction src whole.stop = .error e ∨
    (fraction src whole.stop = .ok none ∧ exponent src whole.stop = .error e) ∨
    ∃ f, fraction src whole.stop = .ok (some f) ∧ exponent src f.stop = .error e := by
  unfold decimalTail
  split <;> simp_all [withExponent_error]

end Spec.TypeScript
