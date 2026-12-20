import Spec.TypeScript.Lexical.StringCharacter

namespace Spec.TypeScript

variable {src : Source} {pos : Nat} {d : Diagnostic}

theorem escapedCharacter_error :
    escapedCharacter src pos = .error d ↔
      sourceCharacter src pos = .error d ∨
      sourceCharacter src pos = .eof ∧ d = ⟨.unexpectedEndOfText, pos⟩ := by
  unfold escapedCharacter
  grind

theorem escapeSequence_error :
    escapeSequence src pos = .error d ↔
      ∃ start, matchBytes src pos [92] = some start ∧ lineContinuation src pos = none ∧
        ((∃ next, legacyEscape src pos = some ⟨.octal, next⟩ ∧ d = ⟨.legacyOctalEscape, pos⟩) ∨
         (∃ next, legacyEscape src pos = some ⟨.nonOctalDecimal, next⟩ ∧
           d = ⟨.nonOctalDecimalEscape, pos⟩) ∨
         legacyEscape src pos = none ∧
           (hexEscape src pos = .error d ∨
            hexEscape src pos = .ok none ∧
              (stringUnicodeEscape src pos = .error d ∨
               stringUnicodeEscape src pos = .ok none ∧
                 (sourceCharacter src start = .error d ∨
                  sourceCharacter src start = .eof ∧ d = ⟨.unexpectedEndOfText, start⟩)))) := by
  unfold escapeSequence
  cases matchBytes src pos [92] with
  | none => simp
  | some start =>
    simp only [Option.some.injEq, exists_eq_left', ← escapedCharacter_error]
    cases lineContinuation src pos with
    | some => simp
    | none =>
      cases legacyEscape src pos with
      | some e =>
        obtain ⟨kind, next⟩ := e
        cases kind <;> simp [eq_comm]
      | none => grind

theorem rawStringCharacter_error :
    rawStringCharacter src pos = .error d ↔
      sourceCharacter src pos = .error d ∨
      d = ⟨.unterminatedString, pos⟩ ∧
        (sourceCharacter src pos = .eof ∨
         ∃ value next, sourceCharacter src pos = .scalar value next ∧ (value = 10 ∨ value = 13)) := by
  unfold rawStringCharacter
  cases sourceCharacter src pos <;> simp [eq_comm]
  split <;> grind

theorem stringCharacter_error {quote : StringQuote} :
    stringCharacter src pos quote = .error d ↔
      matchBytes src pos [quote.byte] = none ∧
        (escapeSequence src pos = .error d ∨
         escapeSequence src pos = .ok none ∧
           (sourceCharacter src pos = .error d ∨
            d = ⟨.unterminatedString, pos⟩ ∧
              (sourceCharacter src pos = .eof ∨
               ∃ v n, sourceCharacter src pos = .scalar v n ∧ (v = 10 ∨ v = 13)))) := by
  rw [← rawStringCharacter_error]
  unfold stringCharacter
  grind

end Spec.TypeScript
