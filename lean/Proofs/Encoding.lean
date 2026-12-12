import Aeneas
import SeedbedPython.Funs
import Proofs.Cursor
import Proofs.Name
open Aeneas Aeneas.Std Result

namespace seedbed_python.lexer.encoding

theorem has_byte_order_mark_spec (source : Slice U8) :
  has_byte_order_mark source ⦃ b => b = true → 3 ≤ source.length ⦄ := by
  unfold has_byte_order_mark
  step with cursor.byte_at_spec as ⟨ i ⟩
  split
  · step with cursor.byte_at_spec as ⟨ i1 ⟩
    split
    · step with cursor.byte_at_val_spec as ⟨ i2, h1, h2 ⟩
      intro hb
      rcases Nat.lt_or_ge 2 source.length with g | g
      · scalar_tac
      · have h0 := h2 g
        simp only [decide_eq_true_eq] at hb
        rw [h0] at hb
        cases hb
    · simp
  · simp

theorem text_character_end_spec (source : Slice U8) (pos : Usize) (h : pos.val < source.length) :
  text_character_end source pos ⦃ r => match r with
    | .Ok e => pos.val < e.val ∧ e.val ≤ source.length
    | .Err _ => True ⦄ := by
  unfold text_character_end
  step as ⟨ byte ⟩
  split
  · simp
  · split
    · step as ⟨ e, he ⟩
      exact ⟨by scalar_tac, by scalar_tac⟩
    · step with name.decode_spec source pos h as ⟨ o, ho ⟩
      rcases o with _ | ⟨c, w⟩
      · simp
      · have hw := ho c w rfl
        step as ⟨ e, he ⟩
        exact ⟨by scalar_tac, by scalar_tac⟩

theorem check_text_loop_spec (source : Slice U8) (pos : Usize) :
  check_text_loop source pos ⦃ _ => True ⦄ := by
  unfold check_text_loop
  dsimp only
  split
  next hlt =>
    step with text_character_end_spec source pos hlt as ⟨ r, hr ⟩
    rcases r with e | err
    · step as ⟨ cf, hcf ⟩
      subst hcf
      exact check_text_loop_spec source e
    · step as ⟨ cf, hcf ⟩
      subst hcf
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  next =>
    simp
termination_by source.length - pos.val
decreasing_by scalar_decr_tac

@[step]
theorem check_text_spec (source : Slice U8) :
  check_text source ⦃ _ => True ⦄ :=
  check_text_loop_spec source 0#usize

@[step]
theorem in_run_spec (byte : U8) (run : Run) :
  in_run byte run ⦃ _ => True ⦄ := by
  unfold in_run
  split <;> step*

theorem scan_run_loop_spec (source : Slice U8) (run : Run) (pos : Usize)
    (h : pos.val ≤ source.length) :
  scan_run_loop source run pos ⦃ r => pos.val ≤ r.val ∧ r.val ≤ source.length ⦄ := by
  unfold scan_run_loop
  dsimp only
  split
  next =>
    step as ⟨ b ⟩
    step as ⟨ g ⟩
    split
    next =>
      step as ⟨ pos1, hpos1 ⟩
      step with scan_run_loop_spec source run pos1 (by scalar_tac) as ⟨ r, h1, h2 ⟩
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
theorem scan_run_spec (source : Slice U8) (start : Usize) (run : Run)
    (h : start.val ≤ source.length) :
  scan_run source start run ⦃ r => start.val ≤ r.val ∧ r.val ≤ source.length ⦄ :=
  scan_run_loop_spec source run start h

@[step]
theorem either_spec (byte lower upper : U8) :
  either byte lower upper ⦃ _ => True ⦄ := by
  unfold either
  split <;> simp

@[step]
theorem starts_utf_spec (source : Slice U8) (begin : Usize) (h : begin.val + 2 ≤ source.length) :
  starts_utf source begin ⦃ _ => True ⦄ := by
  unfold starts_utf
  step*

@[step]
theorem names_utf8_spec (source : Slice U8) (begin e : Usize) (h1 : begin.val ≤ e.val)
    (h2 : e.val ≤ source.length) :
  names_utf8 source begin e ⦃ _ => True ⦄ := by
  unfold names_utf8
  step*

@[step]
theorem names_utf_8_spec (source : Slice U8) (begin e : Usize) (h1 : begin.val ≤ e.val)
    (h2 : e.val ≤ source.length) :
  names_utf_8 source begin e ⦃ _ => True ⦄ := by
  unfold names_utf_8
  step*

@[step]
theorem check_name_spec (source : Slice U8) (begin e : Usize) (marked : Bool)
    (h1 : begin.val ≤ e.val) (h2 : e.val ≤ source.length) :
  check_name source begin e marked ⦃ _ => True ⦄ := by
  unfold check_name
  step*

@[step]
theorem at_coding_spec (source : Slice U8) (pos : Usize) (h : pos.val ≤ source.length) :
  at_coding source pos ⦃ b => b = true → pos.val + 7 ≤ source.length ⦄ := by
  unfold at_coding
  step as ⟨ i1, hi1 ⟩
  split
  · simp
  · step*

def Found (source : Slice U8) (r : Option (Usize × Usize)) : Prop :=
  ∀ b e, r = some (b, e) → b.val ≤ e.val ∧ e.val ≤ source.length

theorem found_none (source : Slice U8) : Found source none := by
  intro b e h
  cases h

theorem declared_name_loop_spec (source : Slice U8) (e : Usize) (pos : Usize)
    (h : e.val ≤ source.length) :
  declared_name_loop source e pos ⦃ r => Found source r ⦄ := by
  unfold declared_name_loop
  split
  next hlt =>
    step with at_coding_spec source pos (by scalar_tac) as ⟨ b, hb ⟩
    split
    next hc =>
      have h7 := hb hc
      step as ⟨ i, hi ⟩
      step with scan_run_spec source i Run.SpaceOrTab (by scalar_tac) as ⟨ begin, g1, g2 ⟩
      step with scan_run_spec source begin Run.EncodingName g2 as ⟨ ne, k1, k2 ⟩
      split
      next =>
        simp only [WP.spec_ok]
        intro b' e' heq
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨k1, k2⟩
      next =>
        step as ⟨ pos1, hpos1 ⟩
        exact declared_name_loop_spec source e pos1 h
    next =>
      step as ⟨ pos1, hpos1 ⟩
      exact declared_name_loop_spec source e pos1 h
  next =>
    simp only [WP.spec_ok]
    exact found_none source
termination_by e.val - pos.val
decreasing_by all_goals scalar_decr_tac

theorem declared_name_spec (source : Slice U8) (start e : Usize)
    (h1 : start.val ≤ source.length) (h2 : e.val ≤ source.length) :
  declared_name source start e ⦃ r => Found source r ⦄ := by
  unfold declared_name
  step with scan_run_spec source start Run.LineBlank h1 as ⟨ hash, g1, g2 ⟩
  split
  · simp only [WP.spec_ok]
    exact found_none source
  · step as ⟨ i ⟩
    split
    · simp only [WP.spec_ok]
      exact found_none source
    · step as ⟨ pos, hpos ⟩
      exact declared_name_loop_spec source e pos h2

@[step]
theorem blank_or_comment_spec (source : Slice U8) (start : Usize) (h : start.val ≤ source.length) :
  blank_or_comment source start ⦃ _ => True ⦄ := by
  unfold blank_or_comment
  step*

theorem second_line_name_spec (source : Slice U8) (start first_end : Usize)
    (h1 : start.val ≤ source.length) :
  second_line_name source start first_end ⦃ r => Found source r ⦄ := by
  unfold second_line_name
  step with blank_or_comment_spec source start h1 as ⟨ b ⟩
  split
  · split
    · simp only [WP.spec_ok]
      exact found_none source
    · step as ⟨ second, hs ⟩
      step with scan_run_spec source second Run.LineText (by scalar_tac) as ⟨ se, k1, k2 ⟩
      exact declared_name_spec source second se (by scalar_tac) k2
  · simp only [WP.spec_ok]
    exact found_none source

theorem check_found (source : Slice U8) (marked : Bool) (found : Option (Usize × Usize))
    (h : Found source found) :
  (match found with
    | none => ok (core.result.Result.Ok ())
    | some p =>
      let (begin, e) := p
      check_name source begin e marked) ⦃ _ => True ⦄ := by
  rcases found with _ | ⟨begin, e⟩
  · simp
  · obtain ⟨k1, k2⟩ := h begin e rfl
    exact check_name_spec source begin e marked k1 k2

@[step]
theorem check_declaration_spec (source : Slice U8) (start : Usize) (marked : Bool)
    (h : start.val ≤ source.length) :
  check_declaration source start marked ⦃ _ => True ⦄ := by
  unfold check_declaration
  step with scan_run_spec source start Run.LineText h as ⟨ fe, g1, g2 ⟩
  step with declared_name_spec source start fe h g2 as ⟨ o, ho ⟩
  rcases o with _ | p
  · step with second_line_name_spec source start fe h as ⟨ o2, ho2 ⟩
    exact check_found source marked o2 ho2
  · simp only [Std.bind_ok]
    exact check_found source marked (some p) ho

end seedbed_python.lexer.encoding
