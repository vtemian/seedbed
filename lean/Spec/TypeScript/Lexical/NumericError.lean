import Spec.TypeScript.Lexical.DecimalError
import Spec.TypeScript.Lexical.DigitError
import Spec.TypeScript.Lexical.NumericLiteral

namespace Spec.TypeScript

variable {src : Source} {pos stop : Nat} {e : Diagnostic}

theorem dotFraction_error :
    dotFraction src pos = .error e ↔
      ∃ start, matchBytes src pos [46] = some start ∧ src[start]?.any Radix.decimal.accepts = true ∧
        (requiredDigits src start .decimal = .error e ∨
          ∃ r, digits src start .decimal = .ok (some r) ∧ exponent src r.stop = .error e) := by
  simp only [← requiredDigits_iff]
  unfold dotFraction
  split
  · simp_all
  next start hd =>
    split
    next ht =>
      cases hr : requiredDigits src start .decimal with
      | error => simp [hd, ht, hr]
      | ok r =>
        simp [hd, ht, hr]
        rw [← withExponent_error (dot := true) (part := r)]
        cases withExponent src r true <;> simp [Except.map]
    · simp_all

theorem legacyError_iff {legacy : LegacyInteger} :
    legacyError src pos legacy = e ↔
      (legacy.octal = true ∧ e = ⟨.legacyOctal, pos⟩) ∨
      (legacy.octal = false ∧
        (decimalTail src ⟨legacy.stop, false⟩ = .error e ∨
         (∃ body, decimalTail src ⟨legacy.stop, false⟩ = .ok body) ∧ e = ⟨.leadingZero, pos⟩)) := by
  unfold legacyError
  cases legacy.octal <;> cases decimalTail src ⟨legacy.stop, false⟩ <;> simp [eq_comm]

theorem decimalBody_error :
    decimalBody src pos = .error e ↔
      (∃ legacy, legacyInteger src pos = some legacy ∧ legacyError src pos legacy = e) ∨
      (legacyInteger src pos = none ∧
        (decimalInteger src pos = .error e ∨
         decimalInteger src pos = .ok none ∧ dotFraction src pos = .error e ∨
         ∃ whole, decimalInteger src pos = .ok (some whole) ∧ decimalTail src whole = .error e)) := by
  unfold decimalBody
  split
  · simp_all
  next hl =>
    split
    · simp_all
    · simp_all
    next whole hw =>
      cases hd : decimalTail src whole <;> simp [hl, hw, hd, Except.map]

theorem numericBoundary_some_iff {scientific : Bool} :
    numericBoundary src pos stop scientific = some e ↔
      ∃ b, src[stop]? = some b ∧ b ≠ 92 ∧
        (identifierName src stop = .error e ∨
         ∃ name, identifierName src stop = .ok (some name) ∧
           e = if b = 110 ∧ name.span.stop = stop + 1 then
             ⟨if scientific then .bigintExponent else .bigintFraction, pos⟩
           else ⟨.identifierAfterNumber, stop⟩) := by
  cases hb : src[stop]? with
  | none => simp [numericBoundary, readByte, hb]
  | some b =>
    by_cases hn : b = 92
    · simp [numericBoundary, readByte, hb, hn]
    cases hi : identifierName src stop with
    | error => simp [numericBoundary_error hb hn hi, hn]
    | ok name =>
      cases name
      · simp [numericBoundary, readByte, hb, hn, hi]
      · simp [numericBoundary_identifier hb hn hi, hn, eq_comm]

theorem numericLiteral_error :
    numericLiteral src pos = .error e ↔
      (∃ radix, prefixedInteger src pos radix = .error e) ∨
      (integerPrefix src pos = none ∧
        (decimalBody src pos = .error e ∨
         ∃ body, decimalBody src pos = .ok (some body) ∧
           numericBoundary src pos (decimalNumber src body).stop
             (!body.fraction && body.exponent.isSome) = some e)) := by
  simp only [prefixedInteger_error, ← requiredDigits_error]
  cases hp : integerPrefix src pos with
  | some pair =>
    obtain ⟨radix, start⟩ := pair
    have hs := (integerPrefix_iff.mp hp).2.2.1
    subst start
    cases hr : requiredDigits src (pos + 2) radix <;> simp [numericLiteral, hp, hr]
  | none =>
    cases hd : decimalBody src pos with
    | error => simp [numericLiteral, hp, hd]
    | ok r =>
      cases r with
      | none => simp [numericLiteral, hp, hd]
      | some body =>
        cases hb : numericBoundary src pos (decimalNumber src body).stop
            (!body.fraction && body.exponent.isSome) <;> simp [numericLiteral, hp, hd, hb]

end Spec.TypeScript
