import Proofs.TypeScript.View
import Spec.TypeScript.Checks
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check

open Spec.TypeScript

theorem same_name_spec (src : Slice U8) (a b : text.Span)
    (ha : a.start.val ≤ a.stop.val ∧ a.stop.val ≤ (specSource src).length)
    (hb : b.start.val ≤ b.stop.val ∧ b.stop.val ≤ (specSource src).length) :
    same_name src a b ⦃ r =>
      r = ((specSpan a).bytes (specSource src) == (specSpan b).bytes (specSource src)) ⦄ := by
  simp only [specSource, List.length_map] at ha hb
  unfold same_name
  step as ⟨x, hx, _⟩
  step as ⟨y, hy, _⟩
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 x y
    (by intro u v; simp [liftFun2, core.cmp.impls.PartialEqU8.ne]))
  intro r hr
  apply Bool.eq_iff_iff.2
  rw [hr, Slice.eq_iff, hx, hy, beq_iff_eq]
  simp only [Span.bytes, specSpan, specSource, ← List.map_drop, ← List.map_take, List.slice]
  exact (List.map_injective_iff.2 (fun x y h => UScalar.eq_of_val_eq h)).eq_iff.symm

theorem earlier_spec (x y : Option Usize) :
    earlier x y ⦃ r => r.map (·.val) = Initial.earlier (x.map (·.val)) (y.map (·.val)) ⦄ := by
  cases x <;> cases y <;> simp [earlier, Initial.earlier]
  split <;> simp <;> scalar_tac

end seedbed_typescript.check
