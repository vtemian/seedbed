import Proofs.PHP.Source
import Spec.PHP.Boundaries
open Aeneas Aeneas.Std Result

namespace seedbed_php.tags

open Spec.PHP

@[step]
theorem byte_is_spec (src : Slice U8) (pos offset : Usize) (byte : U8) :
    byte_is src pos offset byte ⦃ r =>
      r = byteIs ((specSource src).drop pos.val) offset.val byte.val ⦄ := by
  unfold byte_is byteIs readByte specSource
  rw [List.getElem?_drop, List.getElem?_map]
  dsimp only
  split
  · rw [List.getElem?_eq_none (by scalar_tac)]
    simp
  · step as ⟨len, hlen⟩
    split
    · rw [List.getElem?_eq_none (by scalar_tac)]
      simp
    · step as ⟨i, hi⟩
      step as ⟨b, hb⟩
      have index : i.val = pos.val + offset.val := by scalar_tac
      rw [← index, List.getElem?_eq_getElem (by scalar_tac)]
      have eq : ∀ a b : U8, a = b ↔ a.val = b.val :=
        fun _ _ => ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
      simp [hb, eq]

@[step]
theorem newline_width_spec (src : Slice U8) (pos : Usize) :
    newline_width src pos ⦃ r => r.val = newline ((specSource src).drop pos.val) ⦄ := by
  unfold newline_width
  rw [newline_bytes]
  step as ⟨cr, hcr⟩
  rw [← hcr]
  cases cr <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  all_goals
    step as ⟨lf, hlf⟩
    rw [← hlf]
    cases lf <;> simp [core.convert.num.FromUsizeBool.from]

@[step]
theorem closing_width_spec (src : Slice U8) (pos : Usize) :
    closing_width src pos ⦃ r => r.map (·.val) = closing ((specSource src).drop pos.val) ⦄ := by
  unfold closing_width
  rw [closing_bytes]
  step as ⟨q, hq⟩
  rw [← hq]
  cases q
  · simp
  simp only [Bool.true_and, ite_true]
  step as ⟨gt, hgt⟩
  rw [← hgt]
  cases gt
  · simp
  have room := byteIs_lt hgt.symm
  have len : (specSource src).length = src.length := by simp [specSource]
  rw [List.length_drop, len] at room
  have hp : pos.val + 2 ≤ src.length := by scalar_tac
  simp only [ite_true]
  step as ⟨after, ha⟩
  step as ⟨n, hn⟩
  have le := (newline_bound ((specSource src).drop after.val)).1
  step as ⟨width, hw⟩
  have pos_eq : after.val = pos.val + 2 := by scalar_tac
  have width_eq : width.val = 2 + n.val := by scalar_tac
  simp [List.drop_drop, width_eq, hn, pos_eq]

theorem closing_width_progress (src : Slice U8) (pos : Usize) :
    closing_width src pos ⦃ r => ∀ n, r = some n → 2 ≤ n.val ∧ pos.val + n.val ≤ src.length ⦄ := by
  apply WP.spec_mono (closing_width_spec src pos)
  rintro _ h n rfl
  obtain ⟨lo, hi⟩ := closing_progress (n := n.val) h.symm
  rw [List.length_drop, show (specSource src).length = src.length by simp [specSource]] at hi
  exact ⟨lo, by scalar_tac⟩

end seedbed_php.tags
