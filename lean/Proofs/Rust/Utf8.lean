import Proofs.Lexical.Utf8
import Proofs.Rust.Input
import Spec.Rust.Utf8
open Aeneas Aeneas.Std Result

namespace Spec.Rust

theorem decodeAt_some {src : Source} {pos value width : Nat} :
    decodeAt src pos = some (value, width) ↔
      Lexical.scalar_value value = true ∧ Lexical.utf8 value <+: src.drop pos ∧
      width = (Lexical.utf8 value).length :=
  Lexical.decode_eq_some _ _ _

theorem decodeAt_none {src : Source} {pos : Nat} :
    decodeAt src pos = none ↔
      ∀ value, Lexical.scalar_value value = true → ¬ Lexical.utf8 value <+: src.drop pos :=
  Lexical.decode_eq_none _

theorem decodeAt_progress {src : Source} {pos value width : Nat}
    (h : decodeAt src pos = some (value, width)) :
    1 ≤ width ∧ width ≤ 4 ∧ pos + width ≤ src.length := by
  obtain ⟨hl, hu, hw⟩ := Lexical.decode_width (src.drop pos) value width h
  rw [List.length_drop] at hw
  exact ⟨hl, hu, by scalar_tac⟩

end Spec.Rust

namespace seedbed_rust.input.utf8

open Spec.Rust

@[step]
theorem tail_byte_spec (src : Slice U8) (pos : Usize) :
    tail_byte src pos ⦃ r => r.val = tailByte (specSource src) pos.val ⦄ := by
  unfold tail_byte tailByte
  step as ⟨byte, h⟩
  unfold readByte at h
  rw [List.getD_eq_getElem?_getD]
  cases byte <;> cases hs : (specSource src)[pos.val]? <;>
    simp [hs, specByteStep] at h ⊢
  exact h.1

@[step]
theorem continuation_spec (b : U8) :
    continuation b ⦃ r => r = true ↔ Spec.Rust.continuation b.val ⦄ := by
  unfold continuation Spec.Rust.continuation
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

@[step]
theorem second_allowed_spec (a b : U8) :
    second_allowed a b ⦃ r => r = true ↔ secondAllowed a.val b.val ⦄ := by
  unfold second_allowed secondAllowed Spec.Rust.continuation
  generalize hx : a.val = x
  split
  rotate_left 4
  · rename_i h1 h2 h3 h4
    apply WP.spec_mono (continuation_spec b)
    intro r hr
    have g1 : x ≠ 0xE0 := fun h => h1 (UScalar.eq_of_val_eq (hx.trans h))
    have g2 : x ≠ 0xED := fun h => h2 (UScalar.eq_of_val_eq (hx.trans h))
    have g3 : x ≠ 0xF0 := fun h => h3 (UScalar.eq_of_val_eq (hx.trans h))
    have g4 : x ≠ 0xF4 := fun h => h4 (UScalar.eq_of_val_eq (hx.trans h))
    simp [hr, Spec.Rust.continuation, g1, g2, g3, g4]
  all_goals (simp [UScalar.val] at hx; subst hx)
  all_goals
    split
    · split
      · simp only [WP.spec_ok, true_iff]
        refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> scalar_tac
      · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        scalar_tac
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      scalar_tac

private theorem tail_in_bounds (src : Slice U8) (i : Nat)
    (h : 0 < (specSource src).getD i 0) : i < src.length := by
  rcases Nat.lt_or_ge i src.length with g | g
  · exact g
  · have g' : (specSource src).length ≤ i := by
      simp only [specSource, List.length_map]
      scalar_tac
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none g'] at h

@[step]
theorem decode_at_spec (src : Slice U8) (pos : Usize) :
    decode_at src pos ⦃ r =>
      r.map (fun p => (p.1.val, p.2.val)) = decodeAt (specSource src) pos.val ⦄ := by
  unfold decode_at decodeAt
  step as ⟨entry, hs⟩
  cases entry with
  | none =>
    have he : (specSource src)[pos.val]? = none := by simpa [readByte] using hs.symm
    rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp he), Spec.Lexical.decode_nil]
    simp
  | some first =>
    obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp hs.symm
    simp [specByteStep] at he
    obtain ⟨hp, heq⟩ := List.getElem?_eq_some_iff.mp hb
    have hf : first.value.val = (specSource src).getD pos.val 0 := by
      simp [List.getD_eq_getElem?_getD, hb, he.1]
    have hx := core.convert.num.FromU32U8.from_val_eq first.value
    simp only
    split
    · have hlt : b < 0x80 := by scalar_tac
      rw [List.drop_eq_getElem_cons hp, heq, Spec.Lexical.decode_ascii _ _ hlt]
      simp [lift, hx, he.1]
    split
    split
    all_goals simp
    rotate_left
    · refine (Spec.Lexical.decode_none_of _ fun c n hc => ?_).symm
      simp only [Spec.Lexical.drop_getD, Nat.add_zero] at hc
      scalar_tac
    · refine (Spec.Lexical.decode_none_of _ fun c n hc => ?_).symm
      simp only [Spec.Lexical.drop_getD, Nat.add_zero] at hc
      scalar_tac
    step as ⟨second, hs2⟩
    unfold tailByte at hs2
    rw [← he.2] at hs2
    step as ⟨b1, hb1⟩
    unfold secondAllowed Spec.Rust.continuation at hb1
    split
    case isFalse =>
      have hn := fun h => ‹¬ b1 = true› (hb1.2 h)
      simp only [WP.spec_ok, Option.map_none]
      refine (Spec.Lexical.decode_none_of _ fun c n hc => ?_).symm
      simp only [Spec.Lexical.drop_getD, Nat.add_zero] at hc
      scalar_tac
    obtain ⟨⟨h21, h22⟩, h23, h24, h25, h26⟩ := hb1.1 ‹_›
    have hy := core.convert.num.FromU32U8.from_val_eq second
    simp only [lift]
    step as ⟨y, ey⟩
    split
    · step*
      rw [Spec.Lexical.decode_two_some _ first.value.val second.val
        (by rw [Spec.Lexical.drop_getD, Nat.add_zero, hf]) (by rw [Spec.Lexical.drop_getD, hs2])
        (by scalar_tac) (by scalar_tac) h21 h22]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      constructor <;> scalar_tac
    have hl := tail_in_bounds src (pos.val + 1) (by rw [← hs2]; scalar_tac)
    step as ⟨i, hi⟩
    step as ⟨third, hs3⟩
    unfold tailByte at hs3
    rw [hi] at hs3
    step as ⟨b2, hb2⟩
    unfold Spec.Rust.continuation at hb2
    split
    case isFalse =>
      have hn := fun h => ‹¬ b2 = true› (hb2.2 h)
      simp only [WP.spec_ok, Option.map_none]
      refine (Spec.Lexical.decode_none_of _ fun c n hc => ?_).symm
      simp only [Spec.Lexical.drop_getD, Nat.add_zero] at hc
      scalar_tac
    have hd := hb2.1 ‹_›
    have hz := core.convert.num.FromU32U8.from_val_eq third
    step as ⟨z, ez⟩
    split
    · step*
      rw [Spec.Lexical.decode_three_some _ first.value.val second.val third.val
        (by rw [Spec.Lexical.drop_getD, Nat.add_zero, hf]) (by rw [Spec.Lexical.drop_getD, hs2])
        (by rw [Spec.Lexical.drop_getD, hs3]) (by scalar_tac) (by scalar_tac)
        h21 h22 hd.1 hd.2 h23 h24]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      constructor <;> scalar_tac
    have hl' := tail_in_bounds src (pos.val + 2) (by rw [← hs3]; scalar_tac)
    step as ⟨j, hj⟩
    step as ⟨fourth, hs4⟩
    unfold tailByte at hs4
    rw [hj] at hs4
    step as ⟨b3, hb3⟩
    unfold Spec.Rust.continuation at hb3
    split
    · have hu := hb3.1 ‹_›
      have hw := core.convert.num.FromU32U8.from_val_eq fourth
      step*
      rw [Spec.Lexical.decode_four_some _ first.value.val second.val third.val fourth.val
        (by rw [Spec.Lexical.drop_getD, Nat.add_zero, hf]) (by rw [Spec.Lexical.drop_getD, hs2])
        (by rw [Spec.Lexical.drop_getD, hs3]) (by rw [Spec.Lexical.drop_getD, hs4])
        (by scalar_tac) (by scalar_tac) h21 h22 hd.1 hd.2 hu.1 hu.2 h25 h26]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      constructor <;> scalar_tac
    · have hn := fun h => ‹¬ b3 = true› (hb3.2 h)
      simp only [WP.spec_ok, Option.map_none]
      refine (Spec.Lexical.decode_none_of _ fun c n hc => ?_).symm
      simp only [Spec.Lexical.drop_getD, Nat.add_zero] at hc
      scalar_tac

end seedbed_rust.input.utf8
