import Proofs.TypeScript.Source
import Proofs.TypeScript.Lexical.Character
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.utf8

theorem tail_byte_getD (source : Slice U8) (pos : Usize) :
    tail_byte source pos ⦃ b => b.val = (specSource source).getD pos.val 0 ⦄ := by
  unfold tail_byte
  step as ⟨byte, h⟩
  unfold Spec.TypeScript.readByte at h
  rw [List.getD_eq_getElem?_getD]
  cases byte <;> cases hs : (specSource source)[pos.val]? <;>
    simp [hs, specByteStep] at h ⊢
  exact h.1

theorem is_continuation_iff (byte : U8) :
    is_continuation byte ⦃ b => b = true ↔ 0x80 ≤ byte.val ∧ byte.val ≤ 0xBF ⦄ := by
  unfold is_continuation
  split
  · split
    · simp only [WP.spec_ok, true_iff]
      constructor <;> scalar_tac
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and]
      intro _
      scalar_tac
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and]
    intro _
    scalar_tac

theorem second_in_range_iff (first second : U8) :
    second_in_range first second ⦃ b => b = true ↔ (0x80 ≤ second.val ∧ second.val ≤ 0xBF ∧
      (first.val = 0xE0 → 0xA0 ≤ second.val) ∧ (first.val = 0xED → second.val ≤ 0x9F) ∧
      (first.val = 0xF0 → 0x90 ≤ second.val) ∧ (first.val = 0xF4 → second.val ≤ 0x8F)) ⦄ := by
  unfold second_in_range
  generalize hx : first.val = x
  split
  rotate_left 4
  · rename_i h1 h2 h3 h4
    apply WP.spec_mono (is_continuation_iff second)
    intro b hb
    have g1 : x ≠ 0xE0 := fun h => h1 (UScalar.eq_of_val_eq (hx.trans h))
    have g2 : x ≠ 0xED := fun h => h2 (UScalar.eq_of_val_eq (hx.trans h))
    have g3 : x ≠ 0xF0 := fun h => h3 (UScalar.eq_of_val_eq (hx.trans h))
    have g4 : x ≠ 0xF4 := fun h => h4 (UScalar.eq_of_val_eq (hx.trans h))
    rw [hb]
    constructor
    · intro h
      refine ⟨h.1, h.2, ?_, ?_, ?_, ?_⟩ <;> intro e <;> scalar_tac
    · intro h
      exact ⟨h.1, h.2.1⟩
  all_goals (simp [UScalar.val] at hx; subst hx)
  all_goals
    split
    · split
      · simp only [WP.spec_ok, true_iff]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> scalar_tac
      · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        scalar_tac
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      scalar_tac

theorem lt_of_getD (source : Slice U8) (i : Nat) (h : 0 < (specSource source).getD i 0) :
    i < source.length := by
  rcases Nat.lt_or_ge i source.length with g | g
  · exact g
  · have g' : (specSource source).length ≤ i := by simp only [specSource, List.length_map]; scalar_tac
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none g'] at h

@[step]
theorem payload_spec (byte : U8) (h : 128 ≤ byte.val) :
    payload byte ⦃ r => r.val + 128 = byte.val ⦄ := by
  unfold payload
  have := core.convert.num.FromU32U8.from_val_eq byte
  simp only [lift]
  step*

end seedbed_typescript.scanner.utf8
