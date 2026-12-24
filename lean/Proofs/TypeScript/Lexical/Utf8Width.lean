import Proofs.TypeScript.Lexical.Utf8Byte
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.utf8

theorem decode_two_eq (source : Slice U8) (pos : Usize) (first : U8)
    (hp : pos.val < source.length) (hf : first.val = (specSource source).getD pos.val 0)
    (h1 : 194 ≤ first.val) (h2 : first.val ≤ 223) :
    decode_two source pos first ⦃ r => r.map (fun p => (p.1.val, p.2.val)) =
      Spec.Lexical.decode ((specSource source).drop pos.val) ⦄ := by
  unfold decode_two
  step as ⟨i, hi⟩
  step with tail_byte_getD as ⟨second, hs⟩
  rw [hi] at hs
  step with is_continuation_iff as ⟨b, hb⟩
  split
  · have hc := hb.1 ‹_›
    have := core.convert.num.FromU32U8.from_val_eq first
    simp only [lift]
    step*
    rw [Spec.Lexical.decode_two_some _ first.val second.val
      (by rw [Spec.Lexical.drop_getD, Nat.add_zero, hf]) (by rw [Spec.Lexical.drop_getD, hs])
      h1 h2 hc.1 hc.2]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    constructor <;> scalar_tac
  · have hn : ¬ (0x80 ≤ second.val ∧ second.val ≤ 0xBF) := fun h => ‹¬ b = true› (hb.2 h)
    simp only [WP.spec_ok, Option.map_none]
    refine (Spec.Lexical.decode_none_of _ fun c n hc => ?_).symm
    simp only [Spec.Lexical.drop_getD, Nat.add_zero] at hc
    scalar_tac

theorem decode_three_eq (source : Slice U8) (pos : Usize) (first : U8)
    (hp : pos.val < source.length) (hf : first.val = (specSource source).getD pos.val 0)
    (h1 : 224 ≤ first.val) (h2 : first.val ≤ 239) :
    decode_three source pos first ⦃ r => r.map (fun p => (p.1.val, p.2.val)) =
      Spec.Lexical.decode ((specSource source).drop pos.val) ⦄ := by
  unfold decode_three
  step as ⟨i, hi⟩
  step with tail_byte_getD as ⟨second, hs⟩
  rw [hi] at hs
  step with second_in_range_iff as ⟨b, hb⟩
  split
  · have hc := hb.1 ‹_›
    have hl := lt_of_getD source (pos.val + 1) (by rw [← hs]; scalar_tac)
    step as ⟨i1, hi1⟩
    step with tail_byte_getD as ⟨third, ht⟩
    rw [hi1] at ht
    step with is_continuation_iff as ⟨b1, hb1⟩
    split
    · have hd := hb1.1 ‹_›
      have := core.convert.num.FromU32U8.from_val_eq first
      simp only [lift]
      step*
      rw [Spec.Lexical.decode_three_some _ first.val second.val third.val
        (by rw [Spec.Lexical.drop_getD, Nat.add_zero, hf]) (by rw [Spec.Lexical.drop_getD, hs])
        (by rw [Spec.Lexical.drop_getD, ht]) h1 h2 hc.1 hc.2.1 hd.1 hd.2 hc.2.2.1 hc.2.2.2.1]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      constructor <;> scalar_tac
    · have hn : ¬ (0x80 ≤ third.val ∧ third.val ≤ 0xBF) := fun h => ‹¬ b1 = true› (hb1.2 h)
      simp only [WP.spec_ok, Option.map_none]
      refine (Spec.Lexical.decode_none_of _ fun c n hc => ?_).symm
      simp only [Spec.Lexical.drop_getD, Nat.add_zero] at hc
      scalar_tac
  · have hn := fun h => ‹¬ b = true› (hb.2 h)
    simp only [WP.spec_ok, Option.map_none]
    refine (Spec.Lexical.decode_none_of _ fun c n hc => ?_).symm
    simp only [Spec.Lexical.drop_getD, Nat.add_zero] at hc
    scalar_tac

theorem decode_four_eq (source : Slice U8) (pos : Usize) (first : U8)
    (hp : pos.val < source.length) (hf : first.val = (specSource source).getD pos.val 0)
    (h1 : 240 ≤ first.val) (h2 : first.val ≤ 244) :
    decode_four source pos first ⦃ r => r.map (fun p => (p.1.val, p.2.val)) =
      Spec.Lexical.decode ((specSource source).drop pos.val) ⦄ := by
  unfold decode_four
  step as ⟨i, hi⟩
  step with tail_byte_getD as ⟨second, hs⟩
  rw [hi] at hs
  step with second_in_range_iff as ⟨b, hb⟩
  split
  · have hc := hb.1 ‹_›
    have hl := lt_of_getD source (pos.val + 1) (by rw [← hs]; scalar_tac)
    step as ⟨i1, hi1⟩
    step with tail_byte_getD as ⟨third, ht⟩
    rw [hi1] at ht
    step with is_continuation_iff as ⟨b1, hb1⟩
    split
    · have hd := hb1.1 ‹_›
      have hl2 := lt_of_getD source (pos.val + 2) (by rw [← ht]; scalar_tac)
      step as ⟨i2, hi2⟩
      step with tail_byte_getD as ⟨fourth, hu⟩
      rw [hi2] at hu
      step with is_continuation_iff as ⟨b2, hb2⟩
      split
      · have he := hb2.1 ‹_›
        have := core.convert.num.FromU32U8.from_val_eq first
        simp only [lift]
        step*
        rw [Spec.Lexical.decode_four_some _ first.val second.val third.val fourth.val
          (by rw [Spec.Lexical.drop_getD, Nat.add_zero, hf]) (by rw [Spec.Lexical.drop_getD, hs])
          (by rw [Spec.Lexical.drop_getD, ht]) (by rw [Spec.Lexical.drop_getD, hu]) h1 h2 hc.1
          hc.2.1 hd.1 hd.2 he.1 he.2 hc.2.2.2.2.1 hc.2.2.2.2.2]
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
        constructor <;> scalar_tac
      · have hn : ¬ (0x80 ≤ fourth.val ∧ fourth.val ≤ 0xBF) := fun h => ‹¬ b2 = true› (hb2.2 h)
        simp only [WP.spec_ok, Option.map_none]
        refine (Spec.Lexical.decode_none_of _ fun c n hc => ?_).symm
        simp only [Spec.Lexical.drop_getD, Nat.add_zero] at hc
        scalar_tac
    · have hn : ¬ (0x80 ≤ third.val ∧ third.val ≤ 0xBF) := fun h => ‹¬ b1 = true› (hb1.2 h)
      simp only [WP.spec_ok, Option.map_none]
      refine (Spec.Lexical.decode_none_of _ fun c n hc => ?_).symm
      simp only [Spec.Lexical.drop_getD, Nat.add_zero] at hc
      scalar_tac
  · have hn := fun h => ‹¬ b = true› (hb.2 h)
    simp only [WP.spec_ok, Option.map_none]
    refine (Spec.Lexical.decode_none_of _ fun c n hc => ?_).symm
    simp only [Spec.Lexical.drop_getD, Nat.add_zero] at hc
    scalar_tac

end seedbed_typescript.scanner.utf8
