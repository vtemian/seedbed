import Proofs.PHP.Boundaries
import Spec.PHP.Opening
open Aeneas Aeneas.Std Result

namespace seedbed_php.tags

def specOpening : Opening → Spec.PHP.Opening
  | .Php => .php
  | .Echo => .echo

@[step]
theorem php_word_spec (src : Slice U8) (pos : Usize) :
    php_word src pos ⦃ r => r = Spec.PHP.phpWord ((specSource src).drop pos.val) ⦄ := by
  unfold php_word
  repeat' step as ⟨b, hb⟩
  simp [Spec.PHP.phpWord, *]

@[step]
theorem tag_gap_spec (src : Slice U8) (pos : Usize) :
    tag_gap src pos ⦃ r => r.map (·.val) = Spec.PHP.tagGap ((specSource src).drop pos.val) ⦄ := by
  unfold tag_gap
  dsimp only
  have len : (specSource src).length = src.length := by simp [specSource]
  split
  · have h : (specSource src).length ≤ pos.val := by scalar_tac
    rw [List.drop_eq_nil_of_le h]
    simp [Spec.PHP.tagGap]
  have hp : pos.val < (specSource src).length := by scalar_tac
  have ne : ((specSource src).drop pos.val).isEmpty = false := by
    rw [List.drop_eq_getElem_cons hp]
    rfl
  step as ⟨s, hs⟩
  step as ⟨t, ht⟩
  rw [Spec.PHP.tagGap_bytes, ne, ← hs, ← ht]
  simp only [Bool.false_eq_true, ite_false]
  split
  · simp
  step as ⟨n, hn⟩
  have hz : n = 0#usize ↔ n.val = 0 := ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
  rw [← hn]
  split <;> simp_all

@[step]
theorem opening_spec (src : Slice U8) (pos : Usize) :
    opening src pos ⦃ r => r.map (fun p => (specOpening p.1, p.2.val)) =
      Spec.PHP.opening ((specSource src).drop pos.val) ⦄ := by
  unfold opening
  rw [Spec.PHP.opening_bytes]
  step as ⟨lt, hlt⟩
  rw [← hlt]
  cases lt
  · simp
  simp only [Bool.true_and, ite_true]
  step as ⟨q, hq⟩
  rw [← hq]
  cases q
  · simp
  simp only [ite_true]
  step as ⟨eq, heq⟩
  rw [← heq]
  cases eq
  case true => simp [specOpening]
  simp only [Bool.false_eq_true, ite_false]
  step as ⟨word, hw⟩
  rw [← hw]
  cases word
  · simp
  have len : (specSource src).length = src.length := by simp [specSource]
  have room := Spec.PHP.phpWord_length hw.symm
  rw [List.length_drop, len] at room
  have hp : pos.val + 5 ≤ src.length := by scalar_tac
  simp only [ite_true]
  step as ⟨after, ha⟩
  step as ⟨gap, hg⟩
  have pos_eq : after.val = pos.val + 5 := by scalar_tac
  rw [List.drop_drop, ← pos_eq, ← hg]
  cases gap with
  | none => simp
  | some n =>
    have bound := (Spec.PHP.tagGap_bound (n := n.val) hg.symm).1
    step as ⟨width, hwidth⟩
    simp [specOpening, show width.val = 5 + n.val by scalar_tac]

theorem opening_progress (src : Slice U8) (pos : Usize) :
    opening src pos ⦃ r => ∀ k n, r = some (k, n) → 3 ≤ n.val ∧ pos.val + n.val ≤ src.length ⦄ := by
  apply WP.spec_mono (opening_spec src pos)
  rintro _ h k n rfl
  obtain ⟨lo, hi⟩ := Spec.PHP.opening_progress (k := specOpening k) (n := n.val) h.symm
  rw [List.length_drop, show (specSource src).length = src.length by simp [specSource]] at hi
  exact ⟨lo, by scalar_tac⟩

end seedbed_php.tags
