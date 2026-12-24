import Spec.TypeScript.Lexical.StringRun
import Spec.TypeScript.Lexical.StringSteps

namespace Spec.TypeScript

variable {src : Source} {pos : Nat} {s : StringLiteral}

theorem stringLiteral_some : stringLiteral src pos = .ok (some s) ↔
    ∃ start stop, matchBytes src pos [s.quote.byte] = some start ∧
      StringSteps src s.quote start stop s.characters ∧
      matchBytes src stop [s.quote.byte] = some (stop + 1) ∧ s.span = ⟨pos, stop + 1⟩ := by
  constructor
  · intro h
    unfold stringLiteral at h
    split at h
    · cases h
    next quote start hs =>
      split at h
      · cases h
      next us stop hr =>
        cases h
        obtain ⟨hv, he⟩ := stringRun_ok.mp hr
        exact ⟨start, stop, stringStart_some.mp hs, hv, stringCharacter_none.mp he, rfl⟩
  · obtain ⟨span, quote, us⟩ := s
    rintro ⟨start, stop, hs, hv, he, hspan⟩
    have hr := stringRun_ok.mpr ⟨hv, stringCharacter_none.mpr he⟩
    dsimp only at hspan hs hr
    simp [stringLiteral, stringStart_some.mpr hs, hr, hspan]

theorem stringLiteral_error {d : Diagnostic} :
    stringLiteral src pos = .error d ↔
      ∃ (quote : StringQuote), ∃ start stop us, matchBytes src pos [quote.byte] = some start ∧
        StringSteps src quote start stop us ∧ stringCharacter src stop quote = .error d := by
  simp only [← stringStart_some]
  constructor
  · intro h
    unfold stringLiteral at h
    split at h
    · contradiction
    next quote start hs =>
      split at h
      next e hr =>
        cases h
        obtain ⟨stop, us, hv, he⟩ := stringRun_error.mp hr
        exact ⟨quote, start, stop, us, hs, hv, he⟩
      · contradiction
  · rintro ⟨quote, start, stop, us, hs, hv, he⟩
    simp only [stringLiteral, hs, stringRun_error.mpr ⟨stop, us, hv, he⟩]

theorem stringLiteral_valid (h : stringLiteral src pos = .ok (some s)) :
    s.span.start = pos ∧ pos + 2 + s.characters.length ≤ s.span.stop ∧
    s.span.stop ≤ src.length ∧ ∀ b ∈ s.value, b < 0x10000 := by
  obtain ⟨start, stop, hs, hv, he, hspan⟩ := stringLiteral_some.mp h
  have hw : start = pos + 1 := (matchBytes_bounds hs).1
  have hl := hv.bounds
  rw [hspan]
  exact ⟨rfl, by dsimp only; grind, (matchBytes_bounds he).2 (by simp), fun _ hb => hv.units_lt hb⟩

end Spec.TypeScript
