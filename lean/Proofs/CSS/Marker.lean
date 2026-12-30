import Proofs.CSS.Token
import Spec.CSS.Marker
open Aeneas Aeneas.Std Result

namespace Spec.CSS

theorem peek_bounds {src : Source} {p : Nat} (h : p ≤ src.length) :
    p ≤ (peek src p).next ∧ (peek src p).next ≤ src.length := by
  rcases Nat.eq_or_lt_of_le h with rfl | lt
  · rw [peek_end (Nat.le_refl _)]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · obtain ⟨lo, hi⟩ := peek_progress lt
    exact ⟨lo.le, hi⟩

theorem markerToken_bom {src : Source} :
    markerToken src 0 = some ⟨.bom, 0, 3⟩ ↔ initialBOM src = true := by
  rw [initialBOM, beq_iff_eq]
  constructor
  · intro hit
    have h : (peek src 0).value = 0xFEFF := by
      simp only [markerToken] at hit
      split_ifs at hit <;> first | assumption | cases hit
    simp only [peek, readScalar, List.drop_zero] at h
    split at h
    · split at h
      · contradiction
      · split at h
        next c width hd =>
          change normalize c = 0xFEFF at h
          have hc : c = 0xFEFF := by
            unfold normalize at h
            split_ifs at h <;> first | contradiction | exact h
          subst c
          obtain ⟨tail, rfl⟩ := (Spec.Lexical.decode_sound _ _ _ hd).2
          rfl
        · contradiction
    · contradiction
  · intro h
    have whole := List.take_append_drop 3 src
    rw [h] at whole
    have hp : List.IsPrefix (Spec.Lexical.utf8 0xFEFF) src := ⟨src.drop 3, whole⟩
    have hd := Spec.Lexical.decode_of_prefix src 0xFEFF (by decide) hp
    obtain ⟨tail, rfl⟩ := hp
    have hl : 0 < (Spec.Lexical.utf8 0xFEFF ++ tail).length := Nat.zero_lt_succ _
    rw [markerToken, peek, readScalar, ite_eq_left hl, List.drop_zero, hd]
    rfl

theorem markerToken_advances {src : Source} {p : Nat} {t : Token}
    (hit : markerToken src p = some t) : t.Advances src.length p := by
  have hp : p < src.length := by
    apply Nat.lt_of_not_ge
    intro he
    rw [markerToken, peek_end he] at hit
    contradiction
  obtain ⟨a, ha⟩ := peek_progress hp
  obtain ⟨b, hb⟩ := peek_bounds ha
  obtain ⟨c, hc⟩ := peek_bounds hb
  obtain ⟨d, hd⟩ := peek_bounds hc
  have ac := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le a b) c
  simp only [markerToken] at hit
  split_ifs at hit <;> cases hit
  · exact ⟨rfl, a, ha, by simp⟩
  · exact ⟨rfl, Nat.lt_of_lt_of_le ac d, hd, by simp⟩
  · exact ⟨rfl, ac, hc, by simp⟩

end Spec.CSS

namespace seedbed_css.marker

@[step]
theorem marker_token_spec (src : Slice U8) (p : Usize) :
    marker_token src p ⦃ r => r.map specToken = Spec.CSS.markerToken (specSource src) p.val ⦄ := by
  unfold marker_token Spec.CSS.markerToken
  step as ⟨a, ha⟩
  have zero : p = 0#usize ↔ p.val = 0 := by constructor <;> intro <;> scalar_tac
  have bom : a.value = 65279#u32 ↔ a.value.val = 0xFEFF := u32_eq_iff _ _
  have lt : a.value = 60#u32 ↔ a.value.val = 60 := u32_eq_iff _ _
  have hy : a.value = 45#u32 ↔ a.value.val = 45 := u32_eq_iff _ _
  simp only [← ha, specScalar, bom, lt, hy, zero]
  split
  · split <;> simp [specToken, specKind]
  split
  · step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    simp only [← hb, specScalar, ← hc, ← hd, Bool.and_eq_true, beq_iff_eq]
    split_ifs <;> simp_all [specToken, specKind, u32_eq_iff]
  split
  · step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    simp only [← hb, specScalar, ← hc, Bool.and_eq_true, beq_iff_eq]
    split_ifs <;> simp_all [specToken, specKind, u32_eq_iff]
  · simp

end seedbed_css.marker
