import Aeneas
import SeedbedPython.Funs
import Proofs.Parser.Bridge
import Proofs.Cursor
import Proofs.Name
import Proofs.Lexical.SourceCharacter
open Aeneas Aeneas.Std Result

namespace Spec.Lexical

theorem decode_some_bytes (w : List Nat) (c n : Nat) (h : decode w = some (c, n)) :
    (c < 0x80 ∧ n = 1 ∧ w.getD 0 0 = c) ∨
    (0x80 ≤ c ∧ c < 0x800 ∧ n = 2 ∧ w.getD 0 0 = 0xC0 + c / 0x40 ∧
      w.getD 1 0 = 0x80 + c % 0x40) ∨
    (0x800 ≤ c ∧ c < 0x10000 ∧ (c < 0xD800 ∨ 0xDFFF < c) ∧ n = 3 ∧
      w.getD 0 0 = 0xE0 + c / 0x1000 ∧ w.getD 1 0 = 0x80 + c / 0x40 % 0x40 ∧
      w.getD 2 0 = 0x80 + c % 0x40) ∨
    (0x10000 ≤ c ∧ c < 0x110000 ∧ n = 4 ∧ w.getD 0 0 = 0xF0 + c / 0x40000 ∧
      w.getD 1 0 = 0x80 + c / 0x1000 % 0x40 ∧ w.getD 2 0 = 0x80 + c / 0x40 % 0x40 ∧
      w.getD 3 0 = 0x80 + c % 0x40) := by
  obtain ⟨hs, ⟨t, rfl⟩, rfl⟩ := (decode_eq_some w c n).1 h
  have hlt := scalar_value_lt c hs
  simp only [scalar_value, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not] at hs
  unfold utf8
  split_ifs with h1 h2 h3
  · exact Or.inl ⟨h1, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨by scalar_tac, h2, rfl, rfl, rfl⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨by scalar_tac, h3, ?_, rfl, rfl, rfl, rfl⟩))
    rcases hs.2 with h | h
    · exact Or.inl (by scalar_tac)
    · exact Or.inr (by scalar_tac)
  · exact Or.inr (Or.inr (Or.inr ⟨by scalar_tac, hlt, rfl, rfl, rfl, rfl, rfl⟩))

theorem decode_none_of (w : List Nat)
    (H : ∀ c n : Nat,
      (c < 0x80 ∧ n = 1 ∧ w.getD 0 0 = c) ∨
      (0x80 ≤ c ∧ c < 0x800 ∧ n = 2 ∧ w.getD 0 0 = 0xC0 + c / 0x40 ∧
        w.getD 1 0 = 0x80 + c % 0x40) ∨
      (0x800 ≤ c ∧ c < 0x10000 ∧ (c < 0xD800 ∨ 0xDFFF < c) ∧ n = 3 ∧
        w.getD 0 0 = 0xE0 + c / 0x1000 ∧ w.getD 1 0 = 0x80 + c / 0x40 % 0x40 ∧
        w.getD 2 0 = 0x80 + c % 0x40) ∨
      (0x10000 ≤ c ∧ c < 0x110000 ∧ n = 4 ∧ w.getD 0 0 = 0xF0 + c / 0x40000 ∧
        w.getD 1 0 = 0x80 + c / 0x1000 % 0x40 ∧ w.getD 2 0 = 0x80 + c / 0x40 % 0x40 ∧
        w.getD 3 0 = 0x80 + c % 0x40) → False) :
    decode w = none := by
  cases hd : decode w with
  | none => rfl
  | some p => exact absurd (decode_some_bytes w p.1 p.2 hd) (H p.1 p.2)

theorem decode_two_some (w : List Nat) (a b : Nat) (ha : w.getD 0 0 = a) (hb : w.getD 1 0 = b)
    (h1 : 0xC2 ≤ a) (h2 : a ≤ 0xDF) (h3 : 0x80 ≤ b) (h4 : b ≤ 0xBF) :
    decode w = some ((a - 0xC0) * 0x40 + (b - 0x80), 2) := by
  rcases w with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp at ha
    scalar_tac
  · simp at hb
    scalar_tac
  simp only [List.getD_cons_zero, List.getD_cons_succ] at ha hb
  subst ha hb
  have hc : utf8 ((x - 0xC0) * 0x40 + (y - 0x80)) = [x, y] := by
    unfold utf8
    split_ifs with g1 g2
    · scalar_tac
    · simp only [List.cons.injEq, and_true]
      constructor <;> scalar_tac
    · scalar_tac
    · scalar_tac
  refine (decode_eq_some _ _ _).2 ⟨?_, ?_, ?_⟩
  · simp only [scalar_value, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not]
    constructor <;> scalar_tac
  · rw [hc]
    exact ⟨t, rfl⟩
  · rw [hc]
    rfl

theorem decode_three_some (w : List Nat) (a b c : Nat) (ha : w.getD 0 0 = a)
    (hb : w.getD 1 0 = b) (hc : w.getD 2 0 = c)
    (h1 : 0xE0 ≤ a) (h2 : a ≤ 0xEF) (h3 : 0x80 ≤ b) (h4 : b ≤ 0xBF) (h5 : 0x80 ≤ c)
    (h6 : c ≤ 0xBF) (h7 : a = 0xE0 → 0xA0 ≤ b) (h8 : a = 0xED → b ≤ 0x9F) :
    decode w = some ((a - 0xE0) * 0x1000 + (b - 0x80) * 0x40 + (c - 0x80), 3) := by
  rcases w with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
  · simp at ha
    scalar_tac
  · simp at hb
    scalar_tac
  · simp at hc
    scalar_tac
  simp only [List.getD_cons_zero, List.getD_cons_succ] at ha hb hc
  subst ha hb hc
  have hu : utf8 ((x - 0xE0) * 0x1000 + (y - 0x80) * 0x40 + (z - 0x80)) = [x, y, z] := by
    unfold utf8
    split_ifs with g1 g2 g3
    · scalar_tac
    · scalar_tac
    · simp only [List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_⟩ <;> scalar_tac
    · scalar_tac
  refine (decode_eq_some _ _ _).2 ⟨?_, ?_, ?_⟩
  · simp only [scalar_value, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not]
    constructor <;> scalar_tac
  · rw [hu]
    exact ⟨t, rfl⟩
  · rw [hu]
    rfl

theorem decode_four_some (w : List Nat) (a b c d : Nat) (ha : w.getD 0 0 = a)
    (hb : w.getD 1 0 = b) (hc : w.getD 2 0 = c) (hd : w.getD 3 0 = d)
    (h1 : 0xF0 ≤ a) (h2 : a ≤ 0xF4) (h3 : 0x80 ≤ b) (h4 : b ≤ 0xBF) (h5 : 0x80 ≤ c)
    (h6 : c ≤ 0xBF) (h7 : 0x80 ≤ d) (h8 : d ≤ 0xBF) (h9 : a = 0xF0 → 0x90 ≤ b)
    (h10 : a = 0xF4 → b ≤ 0x8F) :
    decode w = some ((a - 0xF0) * 0x40000 + (b - 0x80) * 0x1000 + (c - 0x80) * 0x40 + (d - 0x80),
      4) := by
  rcases w with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, t⟩⟩⟩⟩
  · simp at ha
    scalar_tac
  · simp at hb
    scalar_tac
  · simp at hc
    scalar_tac
  · simp at hd
    scalar_tac
  simp only [List.getD_cons_zero, List.getD_cons_succ] at ha hb hc hd
  subst ha hb hc hd
  have hu : utf8 ((x - 0xF0) * 0x40000 + (y - 0x80) * 0x1000 + (z - 0x80) * 0x40 + (u - 0x80)) =
      [x, y, z, u] := by
    unfold utf8
    split_ifs with g1 g2 g3
    · scalar_tac
    · scalar_tac
    · scalar_tac
    · simp only [List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> scalar_tac
  refine (decode_eq_some _ _ _).2 ⟨?_, ?_, ?_⟩
  · simp only [scalar_value, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not]
    constructor <;> scalar_tac
  · rw [hu]
    exact ⟨t, rfl⟩
  · rw [hu]
    rfl

theorem drop_getD (s : List Nat) (p i : Nat) : (s.drop p).getD i 0 = s.getD (p + i) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

end Spec.Lexical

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
