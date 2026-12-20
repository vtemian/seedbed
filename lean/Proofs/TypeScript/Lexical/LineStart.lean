import Proofs.TypeScript.Lexical.Space
import Spec.TypeScript.Lexical.Conflict

namespace Spec.TypeScript

theorem atLineStart_iff {src : Source} {pos : Nat} :
    atLineStart src pos = true ↔ pos = 0 ∨ ∃ i, lineTerminator src i = some pos := by
  simp only [atLineStart, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ((h | ⟨_, h⟩) | ⟨_, h⟩)
    · exact .inl h
    · exact .inr ⟨_, h⟩
    · exact .inr ⟨_, h⟩
  · rintro (h | ⟨i, h⟩)
    · exact .inl (.inl h)
    obtain ⟨c, hs, hc⟩ := matchScalar_some_iff.mp h
    have hw : ∀ v ∈ lineTerminatorCodes.map Prod.snd,
        (Lexical.utf8 v).length = 1 ∨ (Lexical.utf8 v).length = 3 := by decide +kernel
    have he := (sourceCharacter_scalar.mp hs).2.2
    rcases hw c hc with hwidth | hwidth <;> rw [hwidth] at he <;> subst pos
    · exact .inl (.inr ⟨Nat.le_add_left _ _, by rwa [Nat.add_sub_cancel]⟩)
    · exact .inr ⟨Nat.le_add_left _ _, by rwa [Nat.add_sub_cancel]⟩

end Spec.TypeScript
