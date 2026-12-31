import Proofs.Rust.Input
import Spec.Rust.Spelling
open Aeneas Aeneas.Std Result

namespace seedbed_rust

theorem Slice.Insts.CoreCmpPartialEqSlice_spec (left right : Slice U8) :
    (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8).eq left right ⦃ r =>
      r = Spec.Rust.equalBytes (specSource left) (specSource right) ⦄ := by
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 left right
    (by intro u v; simp [liftFun2, core.cmp.impls.PartialEqU8.ne]))
  intro b he
  apply Bool.eq_iff_iff.mpr
  rw [he, Slice.eq_iff]
  simp only [Spec.Rust.equalBytes, beq_iff_eq]
  exact (List.map_injective_iff.mpr (fun x y h => UScalar.eq_of_val_eq h)).eq_iff.symm

namespace spelling

@[step]
private theorem from_byte (i : U8) :
    lift (core.convert.num.FromUsizeU8.from i) ⦃ r => r.val = i.val ⦄ := by
  simp only [lift, WP.spec_ok, core.convert.num.FromUsizeU8.from_val_eq]

private theorem val_byte (x : BitVec 8) : (@UScalar.mk .U8 x).val = x.toNat := rfl

@[step]
theorem byte_index_spec (offset : U32) :
    byte_index offset ⦃ r => r.val = Spec.Rust.byteIndex ⟨offset.bv⟩ ⦄ := by
  change byte_index offset ⦃ r => r.val = offset.val ⦄
  unfold byte_index
  step*
  simp only [r_post, i9_post, i12_post, i5_post, i8_post, i1_post, i4_post, i3_post, i7_post,
    i11_post, i_post, i2_post, i6_post, i10_post, b_post, BitVec.toLEBytes, Nat.reduceSub,
    Nat.reduceGT, ↓reduceIte, List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ]
  simp only [val_byte, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.reducePow]
  simp only [UScalar.bv_toNat]
  scalar_tac

@[step]
theorem spells_spec (src : Slice U8) (start stop : U32) (key : Slice U8) :
    spells src start stop key ⦃ b =>
      b = Spec.Rust.spells (specSource src) start.val stop.val (specSource key) ⦄ := by
  unfold spells
  step as ⟨lo, hlo⟩
  step as ⟨hi, hhi⟩
  change lo.val = start.val at hlo
  change hi.val = stop.val at hhi
  have hl : (specSource src).length = src.length := by simp [specSource]
  rw [← hlo, ← hhi]
  split
  · split
    · have h1 : lo.val ≤ hi.val := by scalar_tac
      have h2 : hi.val ≤ (specSource src).length := by scalar_tac
      step as ⟨bytes, hb, _⟩
      apply WP.spec_mono (Slice.Insts.CoreCmpPartialEqSlice_spec bytes key)
      intro b he
      have eq : specSource bytes = ((specSource src).drop lo.val).take (hi.val - lo.val) := by
        simp only [specSource, hb, List.slice, List.map_take, List.map_drop]
      simp [Spec.Rust.spells, h1, h2, he, eq]
    · simp [Spec.Rust.spells, show ¬hi.val ≤ (specSource src).length by scalar_tac]
  · simp [Spec.Rust.spells, show ¬lo.val ≤ hi.val by scalar_tac]

end spelling
end seedbed_rust
