import Proofs.CSS.Read
import Spec.CSS.Identifier
open Aeneas Aeneas.Std Result

namespace Spec.CSS

theorem peek_progress {src : Source} {p : Nat} (h : p < src.length) :
    p < (peek src p).next ∧ (peek src p).next ≤ src.length := by
  unfold peek
  cases he : readScalar src p with
  | none => exact False.elim (Nat.not_le_of_lt h (readScalar_none.mp he))
  | some s => exact readScalar_progress he

theorem peek_zero {src : Source} {p : Nat} : (peek src p).value = 0 ↔ src.length ≤ p := by
  refine ⟨fun h => ?_, fun h => by rw [peek_end h]⟩
  by_contra hn
  simp only [peek, readScalar, Nat.lt_of_not_ge hn, ↓reduceIte] at h
  split at h
  · contradiction
  · split at h
    · simp [normalize] at h
      split_ifs at h
      contradiction
    · contradiction

end Spec.CSS

namespace seedbed_css

theorem u32_eq_iff (a b : U32) : a = b ↔ a.val = b.val :=
  ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩

namespace identifier

@[step]
theorem peek_spec (src : Slice U8) (p : Usize) :
    peek src p ⦃ r => specScalar r = Spec.CSS.peek (specSource src) p.val ⦄ := by
  unfold peek Spec.CSS.peek
  step as ⟨s, hs⟩
  rw [← hs]
  cases s <;> simp [specScalar]

@[step]
theorem between_spec (lo c hi : U32) :
    between lo c hi ⦃ r => r = Spec.CSS.between lo.val c.val hi.val ⦄ := by
  unfold between
  split <;> simp_all [Spec.CSS.between]

@[step]
theorem wide_start_spec (c : U32) :
    wide_start c ⦃ r => r = Spec.CSS.wideStart c.val ⦄ := by
  unfold wide_start
  repeat' step as ⟨b, hb⟩
  simp [Spec.CSS.wideStart, u32_eq_iff, *]
  apply Bool.eq_iff_iff.mpr
  simp

@[step]
theorem name_start_spec (c : U32) :
    name_start c ⦃ r => r = Spec.CSS.nameStart c.val ⦄ := by
  unfold name_start Spec.CSS.nameStart
  split
  · rw [ite_eq_left (show c.val < 128 by scalar_tac)]
    repeat' split
    all_goals simp_all [Spec.CSS.between, u32_eq_iff]
    all_goals first | decide | assumption
  · rw [ite_eq_right (show ¬ c.val < 128 by scalar_tac)]
    exact wide_start_spec c

@[step]
theorem valid_escape_spec (src : Slice U8) (s : input.Scalar) :
    valid_escape src s ⦃ r => r = Spec.CSS.validEscape (specSource src) (specScalar s) ⦄ := by
  unfold valid_escape Spec.CSS.validEscape
  split
  · step as ⟨t, ht⟩
    rw [← show specScalar t = Spec.CSS.peek (specSource src) (specScalar s).next from ht]
    apply Bool.eq_iff_iff.mpr
    simp [specScalar, u32_eq_iff, show s.value.val = 92 by scalar_tac]
  · simp_all [specScalar, u32_eq_iff]

@[step]
theorem initial_spec (src : Slice U8) (s : input.Scalar) :
    initial src s ⦃ r => r = Spec.CSS.initial (specSource src) (specScalar s) ⦄ := by
  unfold initial Spec.CSS.initial
  step as ⟨b, hb⟩
  rw [show (specScalar s).value = s.value.val from rfl, ← hb]
  cases b
  · exact valid_escape_spec src s
  · simp

@[step]
theorem starts_identifier_spec (src : Slice U8) (p : Usize) :
    starts_identifier src p ⦃ r => r = Spec.CSS.startsIdentifier (specSource src) p.val ⦄ := by
  unfold starts_identifier Spec.CSS.startsIdentifier
  step as ⟨s, hs⟩
  simp only [← hs, specScalar, u32_eq_iff]
  split
  · step as ⟨t, ht⟩
    simp only [← ht, specScalar]
    split
    · simp_all
    · step as ⟨b, hb⟩
      simp_all [specScalar]
  · next h =>
    rw [ite_eq_right (show s.value.val ≠ 45 from h)]
    exact initial_spec src s

end identifier
end seedbed_css
