import Proofs.PHP.Keyword
import Spec.PHP.Full.Visibility
open Aeneas Aeneas.Std Result

namespace seedbed_php.keyword

open Spec.PHP.Full

theorem starts_word_loop_spec (src : Slice U8) (pos : Usize) (word : Slice U8) (i : Usize) :
    starts_word_loop src pos word i ⦃ r =>
      r = Lookahead.starts ((specSource src).drop pos.val) ((specSource word).drop i.val) ⦄ := by
  have size : (specSource word).length = word.length := by simp [specSource]
  have len : (specSource src).length = src.length := by simp [specSource]
  unfold starts_word_loop
  dsimp only
  split
  · have hi : i.val < (specSource word).length := by scalar_tac
    rw [List.drop_eq_getElem_cons hi]
    split
    · have hp : (specSource src).length ≤ pos.val := by scalar_tac
      simp [List.drop_eq_nil_of_le hp, Lookahead.starts, hi]
    have hp : pos.val < (specSource src).length := by scalar_tac
    step as ⟨byte, hb⟩
    step as ⟨folded, hf⟩
    step as ⟨c, hc⟩
    have left : (specSource src)[pos.val] = byte.val := by simp [specSource, hb]
    have right : (specSource word)[i.val] = c.val := by simp [specSource, hc]
    rw [List.drop_eq_getElem_cons hp, Lookahead.starts_cons, left, right, ← hf]
    split
    next ne =>
      have diff : folded.val ≠ c.val := by simpa using ne
      simp [diff]
    next same =>
      have eq : folded.val = c.val := by simpa using same
      simp only [eq, beq_self_eq_true, Bool.true_and]
      step as ⟨next, hn⟩
      step as ⟨j, hj⟩
      rw [← show next.val = pos.val + 1 by scalar_tac, ← show j.val = i.val + 1 by scalar_tac]
      exact starts_word_loop_spec src next word j
  · have hi : (specSource word).length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le hi, Lookahead.starts]
termination_by (specSource word).length - i.val
decreasing_by scalar_tac

@[step]
theorem starts_word_spec (src : Slice U8) (pos : Usize) (word : Slice U8) :
    starts_word src pos word ⦃ r =>
      r = Lookahead.starts ((specSource src).drop pos.val) (specSource word) ⦄ :=
  starts_word_loop_spec src pos word 0#usize

@[step]
theorem after_visibility_spec (src : Slice U8) (pos : Usize) (kind : U16) :
    after_visibility src pos kind ⦃ r =>
      (r.1.val, r.2.val) = Visibility.read kind.val pos.val ((specSource src).drop pos.val) ⦄ := by
  unfold after_visibility
  rw [Visibility.read_eq]
  split
  · have lo : 324 ≤ kind.val := by scalar_tac
    split
    · have hi : kind.val ≤ 326 := by scalar_tac
      simp only [bind_ok, ite_true, lift, lo, hi, true_and]
      step as ⟨hit, h⟩
      change hit = Lookahead.starts ((specSource src).drop pos.val) Visibility.suffix at h
      rw [← h]
      cases hit
      · simp
      have room : 5 ≤ ((specSource src).drop pos.val).length := Lookahead.starts_length h.symm
      rw [List.length_drop, show (specSource src).length = src.length by simp [specSource]] at room
      have enough : pos.val + 5 ≤ src.length := by scalar_tac
      simp only [ite_true]
      step as ⟨id, hid⟩
      step as ⟨stop, hs⟩
      exact ⟨hid, hs⟩
    · simp [show ¬kind.val ≤ 326 by scalar_tac]
  · simp [show ¬324 ≤ kind.val by scalar_tac]

end seedbed_php.keyword
