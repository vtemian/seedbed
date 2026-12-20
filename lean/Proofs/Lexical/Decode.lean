import Aeneas
import SeedbedPython.Funs
import Proofs.Parser.Bridge
import Proofs.Cursor
import Proofs.Name
import Proofs.Lexical.Utf8
open Aeneas Aeneas.Std Result

namespace seedbed_python.lexer.name

open parser

theorem specSrc_getD (source : Slice U8) (i : Nat) (h : i < source.length) :
    (specSrc source).getD i 0 = (source.val[i]!).val := by
  have h' : i < source.val.length := by scalar_tac
  simp [specSrc, List.getD_eq_getElem?_getD, h']

theorem byte_at_getD (source : Slice U8) (pos : Usize) :
    cursor.byte_at source pos ⦃ b => b.val = (specSrc source).getD pos.val 0 ⦄ := by
  apply WP.spec_mono (cursor.byte_at_val_spec source pos)
  intro b hb
  rcases Nat.lt_or_ge pos.val source.length with g | g
  · rw [hb.1 g, specSrc_getD source pos.val g]
  · rw [hb.2 g]
    have g' : source.val.length ≤ pos.val := by scalar_tac
    simp [specSrc, List.getD_eq_getElem?_getD, List.getElem?_eq_none g']

theorem is_continuation_iff (byte : U8) :
    is_continuation byte ⦃ b => b = true ↔ 0x80 ≤ byte.val ∧ byte.val ≤ 0xBF ⦄ := by
  unfold is_continuation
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

theorem second_in_range_iff (first second : U8) :
    second_in_range first second ⦃ b => b = true ↔ (0x80 ≤ second.val ∧ second.val ≤ 0xBF ∧
      (first.val = 0xE0 → 0xA0 ≤ second.val) ∧ (first.val = 0xED → second.val ≤ 0x9F) ∧
      (first.val = 0xF0 → 0x90 ≤ second.val) ∧ (first.val = 0xF4 → second.val ≤ 0x8F)) ⦄ := by
  unfold second_in_range
  generalize hx : first.val = x
  split
  rotate_left 4
  · rename_i h1 h2 h3 h4
    apply WP.spec_mono (is_continuation_iff second)
    intro b hb
    have g1 : x ≠ 0xE0 := fun h => h1 (UScalar.eq_of_val_eq (hx.trans h))
    have g2 : x ≠ 0xED := fun h => h2 (UScalar.eq_of_val_eq (hx.trans h))
    have g3 : x ≠ 0xF0 := fun h => h3 (UScalar.eq_of_val_eq (hx.trans h))
    have g4 : x ≠ 0xF4 := fun h => h4 (UScalar.eq_of_val_eq (hx.trans h))
    rw [hb]
    constructor
    · intro h
      refine ⟨h.1, h.2, ?_, ?_, ?_, ?_⟩ <;> intro e <;> scalar_tac
    · intro h
      exact ⟨h.1, h.2.1⟩
  all_goals (simp [UScalar.val] at hx; subst hx)
  all_goals
    split
    · split
      · simp only [WP.spec_ok, true_iff]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> scalar_tac
      · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        scalar_tac
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      scalar_tac

theorem lt_of_getD (source : Slice U8) (i : Nat) (h : 0 < (specSrc source).getD i 0) :
    i < source.length := by
  rcases Nat.lt_or_ge i source.length with g | g
  · exact g
  · have g' : (specSrc source).length ≤ i := by simp only [specSrc, List.length_map]; scalar_tac
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none g'] at h

theorem decode_two_eq (source : Slice U8) (pos : Usize) (first : U8)
    (hp : pos.val < source.length) (hf : first.val = (specSrc source).getD pos.val 0)
    (h1 : 194 ≤ first.val) (h2 : first.val ≤ 223) :
    decode_two source pos first ⦃ r => r.map (fun p => (p.1.val, p.2.val)) =
      Spec.Lexical.decode ((specSrc source).drop pos.val) ⦄ := by
  unfold decode_two
  step as ⟨i, hi⟩
  step with byte_at_getD as ⟨second, hs⟩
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
    (hp : pos.val < source.length) (hf : first.val = (specSrc source).getD pos.val 0)
    (h1 : 224 ≤ first.val) (h2 : first.val ≤ 239) :
    decode_three source pos first ⦃ r => r.map (fun p => (p.1.val, p.2.val)) =
      Spec.Lexical.decode ((specSrc source).drop pos.val) ⦄ := by
  unfold decode_three
  step as ⟨i, hi⟩
  step with byte_at_getD as ⟨second, hs⟩
  rw [hi] at hs
  step with second_in_range_iff as ⟨b, hb⟩
  split
  · have hc := hb.1 ‹_›
    have hl := lt_of_getD source (pos.val + 1) (by rw [← hs]; scalar_tac)
    step as ⟨i1, hi1⟩
    step with byte_at_getD as ⟨third, ht⟩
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
    (hp : pos.val < source.length) (hf : first.val = (specSrc source).getD pos.val 0)
    (h1 : 240 ≤ first.val) (h2 : first.val ≤ 244) :
    decode_four source pos first ⦃ r => r.map (fun p => (p.1.val, p.2.val)) =
      Spec.Lexical.decode ((specSrc source).drop pos.val) ⦄ := by
  unfold decode_four
  step as ⟨i, hi⟩
  step with byte_at_getD as ⟨second, hs⟩
  rw [hi] at hs
  step with second_in_range_iff as ⟨b, hb⟩
  split
  · have hc := hb.1 ‹_›
    have hl := lt_of_getD source (pos.val + 1) (by rw [← hs]; scalar_tac)
    step as ⟨i1, hi1⟩
    step with byte_at_getD as ⟨third, ht⟩
    rw [hi1] at ht
    step with is_continuation_iff as ⟨b1, hb1⟩
    split
    · have hd := hb1.1 ‹_›
      have hl2 := lt_of_getD source (pos.val + 2) (by rw [← ht]; scalar_tac)
      step as ⟨i2, hi2⟩
      step with byte_at_getD as ⟨fourth, hu⟩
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

theorem decode_spec_eq (source : Slice U8) (pos : Usize) (hp : pos.val < source.length)
    (hb : 0x80 ≤ (source.val[pos.val]!).val) :
    decode source pos ⦃ r => r.map (fun p => (p.1.val, p.2.val)) =
      Spec.Lexical.decode ((specSrc source).drop pos.val) ⦄ := by
  unfold decode
  step with byte_at_getD as ⟨first, hf⟩
  have hb' : 0x80 ≤ first.val := by rw [hf, specSrc_getD source pos.val hp]; exact hb
  repeat' split
  all_goals first
    | (apply decode_two_eq source pos first hp hf <;> scalar_tac)
    | (apply decode_three_eq source pos first hp hf <;> scalar_tac)
    | (apply decode_four_eq source pos first hp hf <;> scalar_tac)
    | (simp only [WP.spec_ok, Option.map_none]
       refine (Spec.Lexical.decode_none_of _ fun c n hc => ?_).symm
       simp only [Spec.Lexical.drop_getD, Nat.add_zero] at hc
       scalar_tac)

end seedbed_python.lexer.name
