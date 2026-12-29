import Aeneas
import SeedbedPython.Funs
import Proofs.Cursor
import Proofs.Name
import Spec.Lexical.Encoding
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

def AsciiSpan (source : Slice U8) (start stop : Nat) : Prop :=
  ∀ i (hi : i < source.val.length), start ≤ i → i < stop →
    source.val[i].val ≠ 0 ∧ source.val[i].val < 128

private theorem ascii_valid_spec (byte : U8) (valid : Bool) :
    (if byte = 0#u8 then ok false else if byte ≥ 128#u8 then ok false else ok valid)
      ⦃ next => next = true ↔ valid = true ∧ byte.val ≠ 0 ∧ byte.val < 128 ⦄ := by
  split
  · subst byte
    simp
  split
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨_, _, hlt⟩
    scalar_tac
  simp only [WP.spec_ok, and_iff_left (show byte.val < 128 by scalar_tac),
    and_iff_left (show byte.val ≠ 0 by scalar_tac)]

private theorem ascii_block_loop_spec (source : Slice U8) (pos index : Usize) (valid : Bool)
    (h : pos.val + 32 ≤ source.length) :
    ascii_block_loop source pos index valid ⦃ b => b = true ↔ valid = true ∧
      AsciiSpan source (pos.val + index.val) (pos.val + 32) ⦄ := by
  unfold ascii_block_loop
  split
  next hlt =>
    simp only [ASCII_BLOCK_WIDTH] at hlt
    step as ⟨i, hi⟩
    step as ⟨byte, hb⟩
    step with ascii_valid_spec byte valid as ⟨v, hv⟩
    step as ⟨j, hj⟩
    step with ascii_block_loop_spec source pos j v h as ⟨b, hr⟩
    rw [hr, hv]
    constructor
    · rintro ⟨⟨head, lo, high⟩, tail⟩
      refine ⟨head, fun p hp hle hlt' => ?_⟩
      by_cases heq : p = i.val
      · subst p
        rw [← hb]
        exact ⟨lo, high⟩
      · exact tail p hp (by scalar_tac) hlt'
    · rintro ⟨head, span⟩
      refine ⟨⟨head, ?_⟩, fun p hp hle hlt' => span p hp (by scalar_tac) hlt'⟩
      rw [hb]
      exact span i.val (by scalar_tac) (by scalar_tac) (by scalar_tac)
  next hge =>
    simp only [ASCII_BLOCK_WIDTH] at hge
    simp only [WP.spec_ok]
    refine and_iff_left ?_ |>.symm
    intro i hi hle hlt
    scalar_tac
termination_by ASCII_BLOCK_WIDTH.val - index.val
decreasing_by scalar_decr_tac

theorem ascii_block_spec (source : Slice U8) (pos : Usize) (h : pos.val ≤ source.length) :
    ascii_block source pos ⦃ b => b = true ↔ pos.val + 32 ≤ source.length ∧
      AsciiSpan source pos.val (pos.val + 32) ⦄ := by
  unfold ascii_block
  step as ⟨remaining, hr⟩
  split
  · rename_i hlt
    simp only [ASCII_BLOCK_WIDTH] at hlt
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨hw, _⟩
    scalar_tac
  rename_i hge
  simp only [ASCII_BLOCK_WIDTH] at hge
  have hw : pos.val + 32 ≤ source.length := by scalar_tac
  step with ascii_block_loop_spec source pos 0#usize true hw as ⟨b, hb⟩
  simpa [hw] using hb

theorem window_stop_spec (source : Slice U8) (start remaining : Usize)
    (h : start.val < source.length) (hr : remaining.val = source.length - start.val) :
    (if remaining < TEXT_WINDOW then ok (Slice.len source) else start + TEXT_WINDOW)
      ⦃ stop => start.val < stop.val ∧ stop.val ≤ source.length ⦄ := by
  split
  · simp only [WP.spec_ok]
    exact ⟨h, Nat.le_refl _⟩
  rename_i hge
  simp only [TEXT_WINDOW] at hge ⊢
  step as ⟨stop, hs⟩
  exact ⟨by scalar_tac, by scalar_tac⟩

private theorem check_window_loop_spec (source : Slice U8) (stop pos : Usize)
    (hs : stop.val ≤ source.length) (hp : pos.val ≤ source.length) :
    check_window_loop source stop pos ⦃ r => match r with
      | .Ok e => stop.val ≤ e.val ∧ e.val ≤ source.length
      | .Err _ => True ⦄ := by
  unfold check_window_loop
  split
  next =>
    step with text_character_end_spec source pos (by scalar_tac) as ⟨r, hr⟩
    rcases r with e | err
    · step as ⟨cf, hcf⟩
      subst hcf
      exact check_window_loop_spec source stop e hs hr.2
    · step as ⟨cf, hcf⟩
      subst hcf
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  next =>
    simp only [WP.spec_ok]
    exact ⟨by scalar_tac, hp⟩
termination_by source.length - pos.val
decreasing_by scalar_decr_tac

theorem check_window_spec (source : Slice U8) (start : Usize) (h : start.val < source.length) :
    check_window source start ⦃ r => match r with
      | .Ok e => start.val < e.val ∧ e.val ≤ source.length
      | .Err _ => True ⦄ := by
  unfold check_window
  step as ⟨remaining, hr⟩
  step with window_stop_spec source start remaining h hr as ⟨stop, hlt, hle⟩
  apply WP.spec_mono (check_window_loop_spec source stop start hle (Nat.le_of_lt h))
  rintro (e | err) hr'
  · exact ⟨Nat.lt_of_lt_of_le hlt hr'.1, hr'.2⟩
  · trivial

theorem check_text_loop_spec (source : Slice U8) (pos : Usize) :
  check_text_loop source pos ⦃ _ => True ⦄ := by
  unfold check_text_loop
  dsimp only
  split
  next hlt =>
    step with ascii_block_spec source pos (Nat.le_of_lt hlt) as ⟨b, hb⟩
    split
    · rename_i ht
      have hw := (hb.mp ht).1
      simp only [ASCII_BLOCK_WIDTH]
      step as ⟨e, he⟩
      exact check_text_loop_spec source e
    step with check_window_spec source pos hlt as ⟨ r, hr ⟩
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
decreasing_by all_goals scalar_decr_tac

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

open Spec.Lexical

private theorem byte_eq (a b : U8) : a = b ↔ a.val = b.val :=
  ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩

private theorem byte_test (a b : U8) : decide (a = b) = (a.val == b.val) := by
  apply Bool.eq_iff_iff.2
  simp [byte_eq]

theorem either_test (byte a b : U8) :
    either byte a b = ok (byte.val == a.val || byte.val == b.val) := by
  unfold either
  split
  · simp_all
  · rw [byte_test]
    congr 1
    apply Bool.eq_iff_iff.2
    simp_all [byte_eq]

private theorem alias_choice (test : Bool) (x y : U8) :
    alias_if test x y = ok (bif test then x else y) := by
  cases test <;> rfl

private theorem choice_val (test : Bool) (x y : U8) :
    (bif test then x else y).val = (bif test then x.val else y.val) := by
  cases test <;> rfl

private theorem alias_cp_eq (state byte : U8) :
    alias_cp state byte ⦃ r => r.val = aliasCp state.val byte.val ⦄ := by
  unfold alias_cp
  split
  case h_8 =>
    simp only [byte_eq] at *
    unfold aliasCp
    repeat' rw [beq_eq_false_iff_ne.mpr (by assumption), Bool.cond_false]
    simp
  all_goals simp only [either_test, alias_choice, bind_ok, WP.spec_ok, choice_val, byte_test]
  all_goals rfl

private theorem alias_ucs_eq (state byte : U8) :
    alias_ucs state byte ⦃ r => r.val = aliasUcs state.val byte.val ⦄ := by
  unfold alias_ucs
  simp only [either_test, bind_ok]
  split
  case h_7 =>
    simp only [byte_eq] at *
    dsimp only [aliasUcs]
    repeat' rw [beq_eq_false_iff_ne.mpr (by assumption), Bool.cond_false]
    exact alias_cp_eq state byte
  all_goals simp only [alias_choice, bind_ok, WP.spec_ok, choice_val, byte_test]
  all_goals rfl

theorem alias_step_eq (state byte : U8) :
    alias_step state byte ⦃ r => r.val = aliasStep state.val byte.val ⦄ := by
  unfold alias_step
  simp only [either_test, bind_ok]
  split
  case h_10 =>
    simp only [byte_eq] at *
    dsimp only [aliasStep]
    repeat' rw [beq_eq_false_iff_ne.mpr (by assumption), Bool.cond_false]
    exact alias_ucs_eq state byte
  all_goals simp only [alias_choice, bind_ok, WP.spec_ok, choice_val, byte_test]
  all_goals rfl

theorem alias_accept_eq (state : U8) :
    alias_accept state ⦃ r => r = aliasAccept state.val ⦄ := by
  unfold alias_accept
  split
  case h_8 =>
    simp only [byte_eq] at *
    simp only [WP.spec_ok, aliasAccept, Bool.false_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    repeat' constructor
    all_goals assumption
  all_goals simp only [WP.spec_ok]
  all_goals rfl

private theorem names_utf8_loop_eq (source : Slice U8) (b e : Usize) (state : U8) (pos : Usize)
    (bound : e.val ≤ source.length) (lo : b.val ≤ pos.val) (hi : pos.val ≤ e.val)
    (hs : state.val = aliasPhase (source.val.map (·.val)) b.val (pos.val - b.val)) :
    names_utf8_loop source e state pos ⦃ r =>
      r.val = aliasPhase (source.val.map (·.val)) b.val (e.val - b.val) ⦄ := by
  unfold names_utf8_loop
  split
  · step as ⟨x, hx⟩
    step with alias_step_eq state x as ⟨nextState, hnext⟩
    step as ⟨j, hj⟩
    apply names_utf8_loop_eq source b e nextState j bound (by scalar_tac) (by scalar_tac)
    rw [show j.val - b.val = pos.val - b.val + 1 by scalar_tac, aliasPhase_succ,
      Nat.add_sub_of_le lo, hnext, hs, hx]
    have h : pos.val < source.val.length := by scalar_tac
    simp [List.getD_eq_getElem?_getD, h]
  · simp only [WP.spec_ok]
    rw [hs, show pos.val = e.val by scalar_tac]
termination_by e.val - pos.val
decreasing_by scalar_decr_tac

@[step]
theorem names_utf8_spec (source : Slice U8) (begin e : Usize) (h1 : begin.val ≤ e.val)
    (h2 : e.val ≤ source.length) :
    names_utf8 source begin e ⦃ r =>
      r = aliasAccept (aliasPhase (source.val.map (·.val)) begin.val (e.val - begin.val)) ⦄ := by
  unfold names_utf8
  step with names_utf8_loop_eq source begin e 0#u8 begin h2 (Nat.le_refl _) h1
      (by rw [Nat.sub_self]; rfl) as ⟨state, hs⟩
  rw [← hs]
  exact alias_accept_eq state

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
