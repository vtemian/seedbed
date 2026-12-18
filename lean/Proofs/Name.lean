import Aeneas
import SeedbedPython.Funs
import Proofs.Cursor
import Proofs.Lexical.NameClass
open Aeneas Aeneas.Std Result

namespace seedbed_python.lexer.name

def Decoded (source : Slice U8) (pos : Nat) (r : Option (U32 × Usize)) : Prop :=
  ∀ c w, r = some (c, w) → 1 ≤ w.val ∧ pos + w.val ≤ source.length

theorem decoded_none (source : Slice U8) (pos : Nat) : Decoded source pos none := by
  intro c w h
  cases h

theorem decoded_some (source : Slice U8) (pos : Nat) (code : U32) (w : Usize)
    (h1 : 1 ≤ w.val) (h2 : pos + w.val ≤ source.length) : Decoded source pos (some (code, w)) := by
  intro c w' h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨h1, h2⟩

theorem inside_of_large (source : Slice U8) (pos : Usize) (b : U8)
    (hb : source.length ≤ pos.val → b = 0#u8) (h : 128 ≤ b.val) : pos.val < source.length := by
  rcases Nat.lt_or_ge pos.val source.length with g | g
  · exact g
  · have := hb g
    subst this
    simp at h

@[step]
theorem is_continuation_spec (byte : U8) :
    is_continuation byte ⦃ b => b = true → 128 ≤ byte.val ∧ byte.val ≤ 191 ⦄ := by
  unfold is_continuation
  split
  · split
    · simp only [WP.spec_ok]
      intro _
      constructor <;> scalar_tac
    · simp
  · simp

@[step]
theorem payload_spec (byte : U8) (h : 128 ≤ byte.val) :
    payload byte ⦃ r => r.val + 128 = byte.val ⦄ := by
  unfold payload
  have := core.convert.num.FromU32U8.from_val_eq byte
  simp only [lift]
  step*

theorem decode_two_spec (source : Slice U8) (pos : Usize) (first : U8)
    (hp : pos.val < source.length) (h1 : 194 ≤ first.val) (h2 : first.val ≤ 223) :
    decode_two source pos first ⦃ r => Decoded source pos.val r ⦄ := by
  unfold decode_two
  step as ⟨i, hi⟩
  step with cursor.byte_at_val_spec as ⟨second, hs1, hs2⟩
  step as ⟨b, hb⟩
  split
  · obtain ⟨c1, c2⟩ := hb (by assumption)
    have hlt := inside_of_large source i second hs2 c1
    have := core.convert.num.FromU32U8.from_val_eq first
    simp only [lift]
    step*
    exact decoded_some _ _ _ _ (by simp) (by scalar_tac)
  · simp only [WP.spec_ok]
    exact decoded_none _ _

@[step]
theorem second_in_range_spec (first second : U8) :
    second_in_range first second ⦃ b => b = true → 128 ≤ second.val ∧ second.val ≤ 191 ⦄ := by
  unfold second_in_range
  split
  rotate_left 4
  · exact is_continuation_spec second
  all_goals
    split
    · split
      · simp only [WP.spec_ok]
        intro _
        constructor <;> scalar_tac
      · simp
    · simp

theorem decode_three_spec (source : Slice U8) (pos : Usize) (first : U8)
    (hp : pos.val < source.length) (h1 : 224 ≤ first.val) (h2 : first.val ≤ 239) :
    decode_three source pos first ⦃ r => Decoded source pos.val r ⦄ := by
  unfold decode_three
  step as ⟨i, hi⟩
  step with cursor.byte_at_val_spec as ⟨second, hs1, hs2⟩
  step as ⟨b, hb⟩
  split
  · obtain ⟨c1, c2⟩ := hb (by assumption)
    have hlt := inside_of_large source i second hs2 c1
    step as ⟨i1, hi1⟩
    step with cursor.byte_at_val_spec as ⟨third, ht1, ht2⟩
    step as ⟨b1, hb1⟩
    split
    · obtain ⟨d1, d2⟩ := hb1 (by assumption)
      have hlt2 := inside_of_large source i1 third ht2 d1
      have := core.convert.num.FromU32U8.from_val_eq first
      simp only [lift]
      step*
      exact decoded_some _ _ _ _ (by simp) (by scalar_tac)
    · simp only [WP.spec_ok]
      exact decoded_none _ _
  · simp only [WP.spec_ok]
    exact decoded_none _ _

theorem decode_four_spec (source : Slice U8) (pos : Usize) (first : U8)
    (hp : pos.val < source.length) (h1 : 240 ≤ first.val) (h2 : first.val ≤ 244) :
    decode_four source pos first ⦃ r => Decoded source pos.val r ⦄ := by
  unfold decode_four
  step as ⟨i, hi⟩
  step with cursor.byte_at_val_spec as ⟨second, hs1, hs2⟩
  step as ⟨b, hb⟩
  split
  · obtain ⟨c1, c2⟩ := hb (by assumption)
    have hlt := inside_of_large source i second hs2 c1
    step as ⟨i1, hi1⟩
    step with cursor.byte_at_val_spec as ⟨third, ht1, ht2⟩
    step as ⟨b1, hb1⟩
    split
    · obtain ⟨d1, d2⟩ := hb1 (by assumption)
      have hlt2 := inside_of_large source i1 third ht2 d1
      step as ⟨i2, hi2⟩
      step with cursor.byte_at_val_spec as ⟨fourth, hf1, hf2⟩
      step as ⟨b2, hb2⟩
      split
      · obtain ⟨e1, e2⟩ := hb2 (by assumption)
        have hlt3 := inside_of_large source i2 fourth hf2 e1
        have := core.convert.num.FromU32U8.from_val_eq first
        simp only [lift]
        step*
        exact decoded_some _ _ _ _ (by simp) (by scalar_tac)
      · simp only [WP.spec_ok]
        exact decoded_none _ _
    · simp only [WP.spec_ok]
      exact decoded_none _ _
  · simp only [WP.spec_ok]
    exact decoded_none _ _

@[step]
theorem decode_spec (source : Slice U8) (pos : Usize) (hp : pos.val < source.length) :
    decode source pos ⦃ r => Decoded source pos.val r ⦄ := by
  unfold decode
  step as ⟨first⟩
  repeat' split
  all_goals first
    | (simp only [WP.spec_ok]; exact decoded_none _ _)
    | (apply decode_two_spec source pos first hp <;> scalar_tac)
    | (apply decode_three_spec source pos first hp <;> scalar_tac)
    | (apply decode_four_spec source pos first hp <;> scalar_tac)

@[step]
theorem in_ranges_loop_spec (ranges : Slice (U32 × U32)) (code : U32) (low high : Usize)
    (h1 : low.val ≤ high.val) (h2 : high.val ≤ ranges.length) :
    in_ranges_loop ranges code low high ⦃ _ => True ⦄ := by
  unfold in_ranges_loop
  split
  · step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨middle, hm⟩
    step as ⟨p, hp⟩
    split
    · step
    · split
      · step as ⟨low1, hl1⟩
        step
      · simp
  · simp
termination_by high.val - low.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem in_ranges_spec (ranges : Slice (U32 × U32)) (code : U32) :
    in_ranges ranges code ⦃ _ => True ⦄ := by
  unfold in_ranges
  step*

@[step]
theorem xid_start_spec (code : U32) : xid.xid_start code ⦃ _ => True ⦄ := by
  unfold xid.xid_start
  repeat' split
  all_goals simp

@[step]
theorem xid_continue_spec (code : U32) : xid.xid_continue code ⦃ _ => True ⦄ := by
  unfold xid.xid_continue
  repeat' split
  all_goals simp

def Width (source : Slice U8) (pos : Nat) (w : Usize) : Prop :=
  w.val = 0 ∨ (1 ≤ w.val ∧ pos + w.val ≤ source.length)

theorem bool_width (source : Slice U8) (pos : Usize) (hp : pos.val < source.length) (b : Bool) :
    Width source pos.val (core.convert.num.FromUsizeBool.from b) := by
  unfold core.convert.num.FromUsizeBool.from
  split
  · right
    constructor <;> scalar_tac
  · left
    simp

theorem table_width (source : Slice U8) (pos : Usize) (code : U32) (w : Usize)
    (h : Decoded source pos.val (some (code, w))) (b : Bool) :
    (if b = true then ok w else ok 0#usize) ⦃ r => Width source pos.val r ⦄ := by
  split
  · simp only [WP.spec_ok]
    exact Or.inr (h code w rfl)
  · simp only [WP.spec_ok]
    left
    simp

@[step]
theorem start_width_spec (source : Slice U8) (pos : Usize) (hp : pos.val < source.length) :
    start_width source pos ⦃ w => Width source pos.val w ⦄ := by
  unfold start_width
  step as ⟨byte, hbyte⟩
  split
  · step as ⟨b⟩
    exact bool_width source pos hp b
  · step as ⟨o, ho⟩
    rcases o with _ | ⟨code, w⟩
    · dsimp only
      simp only [WP.spec_ok]
      left
      simp
    · step as ⟨s⟩
      step as ⟨b⟩
      exact table_width source pos code w ho b

@[step]
theorem continue_width_spec (source : Slice U8) (pos : Usize) (hp : pos.val < source.length) :
    continue_width source pos ⦃ w => Width source pos.val w ⦄ := by
  unfold continue_width
  step as ⟨byte, hbyte⟩
  split
  · step as ⟨b⟩
    exact bool_width source pos hp b
  · step as ⟨o, ho⟩
    rcases o with _ | ⟨code, w⟩
    · dsimp only
      simp only [WP.spec_ok]
      left
      simp
    · step as ⟨s⟩
      step as ⟨b⟩
      exact table_width source pos code w ho b

theorem scan_name_loop_step (source : Slice U8) (pos : Usize) :
    scan_name_loop source pos = (do
      if pos < source.len then
        let width ← continue_width source pos
        if width = 0#usize then ok pos
        else
          let pos1 ← pos + width
          scan_name_loop source pos1
      else ok pos) := by
  conv_lhs => unfold scan_name_loop
  dsimp only
  split
  · have hi : Slice.index_usize source pos = ok (source.val[pos.val]'(by scalar_tac)) := by
      unfold Slice.index_usize
      simp [show pos.val < source.val.length by scalar_tac]
    simp only [continue_width, hi, bind_ok, continuation_class_eq, continuationClass]
    generalize source.val[pos.val]'(by scalar_tac) = byte
    by_cases hb : byte < 128#u8
    · have hlt : byte.val < 128 := by scalar_tac
      simp only [hb, hlt, ↓reduceIte, ascii_continue_eq byte hlt, bind_ok]
      cases Spec.Lexical.name_continue byte.val <;> rfl
    · have hge : ¬ byte.val < 128 := by scalar_tac
      simp only [hb, hge, ↓reduceIte]
      rfl
  · rfl

@[step]
theorem scan_name_loop_spec (source : Slice U8) (pos : Usize) (h : pos.val ≤ source.length) :
    scan_name_loop source pos ⦃ r => pos.val ≤ r.val ∧ r.val ≤ source.length ⦄ := by
  rw [scan_name_loop_step]
  split
  · step as ⟨w, hw⟩
    split
    · simp only [WP.spec_ok]
      exact ⟨Nat.le_refl _, h⟩
    · have hw1 : 1 ≤ w.val ∧ pos.val + w.val ≤ source.length := by
        rcases hw with hw | hw
        · exact absurd (by scalar_tac) (by assumption)
        · exact hw
      step as ⟨pos1, hpos1⟩
      step as ⟨r, h1, h2⟩
      exact ⟨by scalar_tac, h2⟩
  · simp only [WP.spec_ok]
    exact ⟨Nat.le_refl _, h⟩
termination_by source.length - pos.val
decreasing_by scalar_decr_tac

@[step]
theorem scan_name_spec (source : Slice U8) (start : Usize) (h : start.val ≤ source.length) :
    scan_name source start ⦃ r => start.val ≤ r.val ∧ r.val ≤ source.length ⦄ :=
  scan_name_loop_spec source start h

@[step]
theorem starts_name_spec (byte : U8) : starts_name byte ⦃ _ => True ⦄ := by
  unfold starts_name
  step*

theorem lex_name_spec (source : Slice U8) (start : Usize) (h : start.val < source.length) :
    lex_name source start ⦃ r => ∀ e, r = .Ok e → start.val < e.val ∧ e.val ≤ source.length ⦄ := by
  unfold lex_name
  step as ⟨w, hw⟩
  split
  · simp only [WP.spec_ok]
    intro e he
    cases he
  · have hw1 : 1 ≤ w.val ∧ start.val + w.val ≤ source.length := by
      rcases hw with hw | hw
      · exact absurd (by scalar_tac) (by assumption)
      · exact hw
    step as ⟨i, hi⟩
    step as ⟨e, h1, h2⟩
    intro e' he
    simp only [core.result.Result.Ok.injEq] at he
    subst he
    exact ⟨by scalar_tac, h2⟩

end seedbed_python.lexer.name
