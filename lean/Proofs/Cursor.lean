import Aeneas
import SeedbedPython.Funs
open Aeneas Aeneas.Std Result

namespace seedbed_python.lexer.cursor

@[step]
theorem byte_at_spec (source : Slice U8) (pos : Usize) :
  byte_at source pos ⦃ _ => True ⦄ := by
  unfold byte_at
  dsimp only
  split
  · step
  · simp

@[step]
theorem is_name_start_spec (byte : U8) :
  is_name_start byte ⦃ _ => True ⦄ := by
  unfold is_name_start
  repeat (first | split | simp)

@[step]
theorem is_digit_spec (byte : U8) :
  is_digit byte ⦃ _ => True ⦄ := by
  unfold is_digit
  repeat (first | split | simp)

@[step]
theorem is_name_continue_spec (byte : U8) :
  is_name_continue byte ⦃ _ => True ⦄ := by
  unfold is_name_continue
  step*

@[step]
theorem is_line_end_spec (byte : U8) :
  is_line_end byte ⦃ _ => True ⦄ := by
  unfold is_line_end
  split <;> simp

private theorem getElem!_of_lt (l : List U8) (i : Nat) (h : i < l.length) : l[i]! = l[i] := by
  simp [h]

@[step]
theorem scan_spaces_loop_spec (source : Slice U8) (pos : Usize) (h : pos.val ≤ source.length) :
  scan_spaces_loop source pos ⦃ r =>
    pos.val ≤ r.val ∧ r.val ≤ source.length ∧
    (∀ j, pos.val ≤ j → j < r.val → source.val[j]! = 32#u8) ∧
    (r.val < source.length → source.val[r.val]! ≠ 32#u8) ⦄ := by
  unfold scan_spaces_loop
  dsimp only
  split
  next hlt =>
    step as ⟨ b, hb ⟩
    split
    next hsp =>
      step as ⟨ pos1, hpos1 ⟩
      step as ⟨ r, h1, h2, h3, h4 ⟩
      refine ⟨by scalar_tac, h2, ?_, h4⟩
      intro j hj1 hj2
      rcases Nat.eq_or_lt_of_le hj1 with hj | hj
      · rw [← hj, getElem!_of_lt _ _ (by scalar_tac), ← hb, hsp]
      · exact h3 j (by scalar_tac) hj2
    next hsp =>
      simp only [WP.spec_ok]
      refine ⟨Nat.le_refl _, h, fun j hj1 hj2 => absurd hj2 (by scalar_tac), ?_⟩
      intro hr
      rw [getElem!_of_lt _ _ hr, ← hb]
      exact hsp
  next hlt =>
    simp only [WP.spec_ok]
    refine ⟨Nat.le_refl _, h, fun j hj1 hj2 => absurd hj2 (by scalar_tac), ?_⟩
    intro hr
    exact absurd hr (by scalar_tac)
termination_by source.length - pos.val
decreasing_by scalar_decr_tac

@[step]
theorem scan_name_loop_spec (source : Slice U8) (pos : Usize) (h : pos.val ≤ source.length) :
  scan_name_loop source pos ⦃ r => pos.val ≤ r.val ∧ r.val ≤ source.length ⦄ := by
  unfold scan_name_loop
  dsimp only
  split
  next =>
    step
    step
    split
    next =>
      step as ⟨ pos1, hpos1 ⟩
      step as ⟨ r, h1, h2 ⟩
      exact ⟨by scalar_tac, h2⟩
    next =>
      simp only [WP.spec_ok]
      exact ⟨Nat.le_refl _, h⟩
  next =>
    simp only [WP.spec_ok]
    exact ⟨Nat.le_refl _, h⟩
termination_by source.length - pos.val
decreasing_by scalar_decr_tac

@[step]
theorem scan_digits_loop_spec (source : Slice U8) (pos : Usize) (h : pos.val ≤ source.length) :
  scan_digits_loop source pos ⦃ r => pos.val ≤ r.val ∧ r.val ≤ source.length ⦄ := by
  unfold scan_digits_loop
  dsimp only
  split
  next =>
    step
    step
    split
    next =>
      step as ⟨ pos1, hpos1 ⟩
      step as ⟨ r, h1, h2 ⟩
      exact ⟨by scalar_tac, h2⟩
    next =>
      simp only [WP.spec_ok]
      exact ⟨Nat.le_refl _, h⟩
  next =>
    simp only [WP.spec_ok]
    exact ⟨Nat.le_refl _, h⟩
termination_by source.length - pos.val
decreasing_by scalar_decr_tac

@[step]
theorem scan_comment_loop_spec (source : Slice U8) (pos : Usize) (h : pos.val ≤ source.length) :
  scan_comment_loop source pos ⦃ r => pos.val ≤ r.val ∧ r.val ≤ source.length ⦄ := by
  unfold scan_comment_loop
  dsimp only
  split
  next =>
    step
    step
    split
    next =>
      simp only [WP.spec_ok]
      exact ⟨Nat.le_refl _, h⟩
    next =>
      step as ⟨ pos1, hpos1 ⟩
      step as ⟨ r, h1, h2 ⟩
      exact ⟨by scalar_tac, h2⟩
  next =>
    simp only [WP.spec_ok]
    exact ⟨Nat.le_refl _, h⟩
termination_by source.length - pos.val
decreasing_by scalar_decr_tac

@[step]
theorem scan_spaces_spec (source : Slice U8) (start : Usize) (h : start.val ≤ source.length) :
  scan_spaces source start ⦃ r =>
    start.val ≤ r.val ∧ r.val ≤ source.length ∧
    (∀ j, start.val ≤ j → j < r.val → source.val[j]! = 32#u8) ∧
    (r.val < source.length → source.val[r.val]! ≠ 32#u8) ⦄ :=
  scan_spaces_loop_spec source start h

@[step]
theorem scan_name_spec (source : Slice U8) (start : Usize) (h : start.val ≤ source.length) :
  scan_name source start ⦃ r => start.val ≤ r.val ∧ r.val ≤ source.length ⦄ :=
  scan_name_loop_spec source start h

@[step]
theorem scan_digits_spec (source : Slice U8) (start : Usize) (h : start.val ≤ source.length) :
  scan_digits source start ⦃ r => start.val ≤ r.val ∧ r.val ≤ source.length ⦄ :=
  scan_digits_loop_spec source start h

@[step]
theorem scan_comment_spec (source : Slice U8) (start : Usize) (h : start.val ≤ source.length) :
  scan_comment source start ⦃ r => start.val ≤ r.val ∧ r.val ≤ source.length ⦄ :=
  scan_comment_loop_spec source start h

theorem byte_at_val_spec (source : Slice U8) (pos : Usize) :
  byte_at source pos ⦃ b =>
    (pos.val < source.length → b = source.val[pos.val]!) ∧
    (source.length ≤ pos.val → b = 0#u8) ⦄ := by
  unfold byte_at
  dsimp only
  split
  next hlt =>
    step as ⟨ b, hb ⟩
    refine ⟨fun hp => by rw [getElem!_of_lt _ _ hp, hb], fun hp => absurd hp (by scalar_tac)⟩
  next hlt =>
    simp only [WP.spec_ok]
    exact ⟨fun hp => absurd hp (by scalar_tac), by simp⟩

end seedbed_python.lexer.cursor
