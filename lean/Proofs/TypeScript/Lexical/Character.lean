import Proofs.Lexical.Utf8
import Spec.TypeScript.Lexical.Utf8

namespace Spec.TypeScript

theorem utf8Sequence_some {src : Source} {pos value width : Nat} :
    utf8Sequence src pos = some (value, width) ↔
      Lexical.scalar_value value = true ∧ Lexical.utf8 value <+: src.drop pos ∧
      width = (Lexical.utf8 value).length :=
  Lexical.decode_eq_some _ _ _

theorem utf8Sequence_none {src : Source} {pos : Nat} :
    utf8Sequence src pos = none ↔
      ∀ value, Lexical.scalar_value value = true → ¬ Lexical.utf8 value <+: src.drop pos :=
  Lexical.decode_eq_none _

theorem utf8Sequence_bounds {src : Source} {pos value width : Nat}
    (h : utf8Sequence src pos = some (value, width)) :
    1 ≤ width ∧ width ≤ 4 ∧ pos + width ≤ src.length := by
  obtain ⟨hl, hu, hw⟩ := Lexical.decode_width (src.drop pos) value width h
  rw [List.length_drop] at hw
  exact ⟨hl, hu, by scalar_tac⟩

theorem sourceCharacter_scalar {src : Source} {pos value next : Nat} :
    sourceCharacter src pos = .scalar value next ↔
      Lexical.scalar_value value = true ∧ Lexical.utf8 value <+: src.drop pos ∧
      next = pos + (Lexical.utf8 value).length := by
  constructor
  · intro h
    unfold sourceCharacter at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    next v w hw =>
      cases h
      obtain ⟨hs, hp, rfl⟩ := utf8Sequence_some.mp hw
      exact ⟨hs, hp, rfl⟩
  · rintro ⟨hs, hp, rfl⟩
    have hw := utf8Sequence_some.mpr ⟨hs, hp, rfl⟩
    obtain ⟨hl, _, he⟩ := utf8Sequence_bounds hw
    have h : pos < src.length := by scalar_tac
    simp [sourceCharacter, Nat.not_lt_of_ge h.le, h.ne, hw]

theorem sourceCharacter_progress {src : Source} {pos value next : Nat}
    (h : sourceCharacter src pos = .scalar value next) : pos < next ∧ next ≤ src.length := by
  obtain ⟨hs, hp, rfl⟩ := sourceCharacter_scalar.mp h
  obtain ⟨hl, _, he⟩ := utf8Sequence_bounds (utf8Sequence_some.mpr ⟨hs, hp, rfl⟩)
  exact ⟨by scalar_tac, he⟩

theorem sourceCharacter_eof {src : Source} {pos : Nat} :
    sourceCharacter src pos = .eof ↔ pos = src.length := by
  unfold sourceCharacter
  split
  · next h => simp [Nat.ne_of_gt h]
  split
  · next h => simp [h]
  next h => split <;> simp [h]

theorem sourceCharacter_invalid {src : Source} {pos : Nat} :
    sourceCharacter src pos = .error ⟨.invalidUtf8, pos⟩ ↔
      pos < src.length ∧
      ∀ value, Lexical.scalar_value value = true → ¬ Lexical.utf8 value <+: src.drop pos := by
  rw [← utf8Sequence_none]
  by_cases h : pos < src.length
  · simp only [sourceCharacter, Nat.not_lt_of_ge h.le, h.ne, h, ↓reduceIte, true_and]
    split <;> simp_all
  · rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt h) with he | he
    · simp [sourceCharacter, he]
    · simp [sourceCharacter, he, h]

end Spec.TypeScript
