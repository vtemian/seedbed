import Proofs.CSS.Token
import Spec.CSS.Comment
open Aeneas Aeneas.Std Result

namespace seedbed_css.comment

private theorem pair_short (src : Slice U8) (p : Usize) (a b : U8)
    (h : src.length < p.val + 2) :
    Spec.CSS.pairAt (specSource src) p.val a.val b.val = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have bound := Spec.CSS.pairAt_bound hit
  rw [specSource_length] at bound
  exact Nat.not_lt_of_ge bound h

@[step]
theorem pair_at_spec (src : Slice U8) (p : Usize) (a b : U8) :
    pair_at src p a b ⦃ r => r = Spec.CSS.pairAt (specSource src) p.val a.val b.val ⦄ := by
  unfold pair_at
  dsimp only
  split
  · simp [pair_short src p a b (by scalar_tac)]
  step as ⟨len, hl⟩
  split
  · simp [pair_short src p a b (by scalar_tac)]
  step as ⟨x, hx⟩
  unfold Spec.CSS.pairAt specSource
  rw [List.getElem?_map, List.getElem?_eq_getElem (by scalar_tac), ← hx]
  split
  next same =>
    step as ⟨q, hq⟩
    step as ⟨y, hy⟩
    rw [List.getElem?_map, ← hq, List.getElem?_eq_getElem (by scalar_tac), ← hy, same]
    apply Bool.eq_iff_iff.mpr
    simp
    exact ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩
  · simp_all

theorem comment_end_loop_spec (src : Slice U8) (p : Usize) :
    comment_end_loop src p ⦃ r => r.val = Spec.CSS.commentEnd (specSource src) p.val ⦄ := by
  unfold comment_end_loop
  rw [Spec.CSS.commentEnd]
  dsimp only
  split
  · have hp : p.val < (specSource src).length := by rw [specSource_length]; scalar_tac
    rw [dite_eq_left hp]
    step as ⟨b, hb⟩
    rw [← hb]
    split
    next hit =>
      have h := Spec.CSS.pairAt_bound (hb.symm.trans hit)
      rw [specSource_length] at h
      step
      assumption
    · step as ⟨q, hq⟩
      rw [← hq]
      exact comment_end_loop_spec src q
  · rw [dite_eq_right (by rw [specSource_length]; scalar_tac)]
    simp
termination_by src.length - p.val
decreasing_by scalar_decr_tac

@[step]
theorem comment_end_spec (src : Slice U8) (p : Usize) :
    comment_end src p ⦃ r => r.val = Spec.CSS.commentEnd (specSource src) p.val ⦄ :=
  comment_end_loop_spec src p

@[step]
theorem comment_token_spec (src : Slice U8) (p : Usize) :
    comment_token src p ⦃ r => r.map specToken = Spec.CSS.commentToken (specSource src) p.val ⦄ := by
  unfold comment_token Spec.CSS.commentToken
  step as ⟨b, hb⟩
  rw [← hb]
  split
  next hit =>
    have h := Spec.CSS.pairAt_bound (hb.symm.trans hit)
    rw [specSource_length] at h
    step as ⟨q, hq⟩
    step as ⟨r, hr⟩
    simp [specToken, specKind, hr, hq]
  · simp

end seedbed_css.comment
