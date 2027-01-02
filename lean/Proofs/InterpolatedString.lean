import Aeneas
import SeedbedPython.Funs
import Proofs.Cursor
import Proofs.String
open Aeneas Aeneas.Std Result

namespace seedbed_python.lexer.interpolated_string

variable {compact : Bool}

def Ahead (source : Slice U8) (pos : Nat)
    (r : core.result.Result (Usize × Bool) error.LexError) : Prop :=
  ∀ e, r = .Ok e → pos < e.1.val ∧ e.1.val ≤ source.length

theorem ahead_err (source : Slice U8) (pos : Nat) (err : error.LexError) :
    Ahead source pos (.Err err) := by
  intro e he
  cases he

theorem ahead_ok (source : Slice U8) (pos : Nat) (e : Usize) (named : Bool) (h1 : pos < e.val)
    (h2 : e.val ≤ source.length) : Ahead source pos (.Ok (e, named)) := by
  intro x hx
  cases hx
  exact ⟨h1, h2⟩

theorem inside (source : Slice U8) (pos : Usize) (b x : U8)
    (hb : source.length ≤ pos.val → b = 0#u8) (heq : b = x) (hx : x ≠ 0#u8) :
    pos.val < source.length := by
  rcases Nat.lt_or_ge pos.val source.length with g | g
  · exact g
  · have h0 := hb g
    rw [heq] at h0
    exact absurd h0 hx

@[step]
theorem is_text_spec (context : Context) : is_text context ⦃ _ => True ⦄ := by
  unfold is_text
  split <;> simp

@[step]
theorem is_spec_spec (context : Context) : is_spec context ⦃ _ => True ⦄ := by
  unfold is_spec
  split <;> simp

@[step]
theorem is_field_spec (context : Context) : is_field context ⦃ _ => True ⦄ := by
  unfold is_field
  split <;> simp

@[step]
theorem doubles_braces_spec (context : Context) : doubles_braces context ⦃ _ => True ⦄ := by
  unfold doubles_braces
  split <;> simp

@[step]
theorem unterminated_spec (context : Context) : unterminated context ⦃ _ => True ⦄ := by
  unfold unterminated
  simp

@[step]
theorem line_end_error_spec (pos : Usize) (context : Context) :
    line_end_error pos context ⦃ _ => True ⦄ := by
  unfold line_end_error
  step*

@[step]
theorem opens_field_spec (source : Slice U8) (pos : Usize) (context : Context)
    (hp : pos.val < source.length) (hs : source.length + 2 ≤ Usize.max) :
    opens_field source pos context ⦃ _ => True ⦄ := by
  unfold opens_field
  step
  split
  · step
    split
    · step*
    · simp
  · simp

@[step]
theorem closes_spec_spec (source : Slice U8) (pos : Usize) (context : Context) :
    closes_spec source pos context ⦃ _ => True ⦄ := by
  unfold closes_spec
  step*

theorem closes_val_spec (source : Slice U8) (pos : Usize) (context : Context)
    (hq : context.quote ≠ 0#u8) (hp : pos.val < source.length)
    (hs : source.length + 2 ≤ Usize.max) :
    closes source pos context ⦃ b => b = true →
      pos.val < source.length ∧ (context.triple = true → pos.val + 2 < source.length) ⦄ := by
  unfold closes
  step with cursor.byte_at_val_spec as ⟨b0, h01, h02⟩
  split
  · next he0 =>
    have g0 := inside source pos b0 _ h02 he0 hq
    split
    · next ht =>
      step as ⟨i1, hi1⟩
      step with cursor.byte_at_val_spec as ⟨b1, h11, h12⟩
      split
      · step as ⟨i2, hi2⟩
        step with cursor.byte_at_val_spec as ⟨b2, h21, h22⟩
        intro he2
        have g2 := inside source i2 b2 _ h22 (of_decide_eq_true he2) hq
        exact ⟨g0, fun _ => by scalar_tac⟩
      · simp
    · simp only [WP.spec_ok]
      intro _
      exact ⟨g0, fun h => by simp_all⟩
  · simp

@[step]
theorem closes_spec' (source : Slice U8) (pos : Usize) (context : Context)
    (hp : pos.val < source.length) (hs : source.length + 2 ≤ Usize.max) :
    closes source pos context ⦃ _ => True ⦄ := by
  unfold closes
  step*

@[step]
theorem text_stops_spec (source : Slice U8) (pos : Usize) (context : Context) (named : Bool)
    (hp : pos.val < source.length) (hs : source.length + 2 ≤ Usize.max) :
    text_stops source pos context named ⦃ _ => True ⦄ := by
  unfold text_stops
  step*

theorem skip_doubled_brace_spec (source : Slice U8) (pos : Usize) (context : Context)
    (hp : pos.val < source.length) (hb : source.val[pos.val]! ≠ 0#u8) :
    skip_doubled_brace source pos context ⦃ r => string.After source pos.val r ⦄ := by
  unfold skip_doubled_brace
  step
  split
  · step as ⟨i, hi⟩
    step with cursor.byte_at_val_spec as ⟨i1, h11, h12⟩
    step as ⟨i2, hi2⟩
    split
    · next heq =>
      have hb' : i2 ≠ 0#u8 := by
        intro h0
        apply hb
        rw [← h0, hi2]
        simp [List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem (show pos.val < source.val.length by scalar_tac)]
      have g := inside source i i1 i2 h12 heq hb'
      step as ⟨i3, hi3⟩
      exact string.after_ok _ _ _ (by scalar_tac) (by scalar_tac)
    · simp only [WP.spec_ok]
      exact string.after_err _ _ _
  · simp only [WP.spec_ok]
    exact string.after_err _ _ _

theorem character_end_ahead (source : Slice U8) (pos next : Usize) (named : Bool)
    (hn : pos.val ≤ next.val) (hp : next.val < source.length) (hs : source.length + 2 ≤ Usize.max) :
    (do
      let r ← string.character_end source next string.Literal.Text
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (val, named))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Usize × Bool) (core.convert.FromSame error.LexError) residual)
      ⦃ r => Ahead source pos.val r ⦄ := by
  step with string.character_end_spec source next string.Literal.Text hp hs as ⟨r, hr⟩
  step as ⟨cf, hcf⟩
  rcases r with v | err
  · obtain ⟨v1, v2⟩ := hr v rfl
    subst hcf
    simp only [WP.spec_ok]
    exact ahead_ok _ _ _ _ (Nat.lt_of_le_of_lt hn v1) v2
  · subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Ahead]

theorem brace_ahead (source : Slice U8) (pos : Usize) (context : Context)
    (hp : pos.val < source.length) (hb : source.val[pos.val]! ≠ 0#u8) :
    (do
      let r ← skip_doubled_brace source pos context
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (val, false))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Usize × Bool) (core.convert.FromSame error.LexError) residual)
      ⦃ r => Ahead source pos.val r ⦄ := by
  step with skip_doubled_brace_spec source pos context hp hb as ⟨r, hr⟩
  step as ⟨cf, hcf⟩
  rcases r with v | err
  · obtain ⟨v1, v2⟩ := hr v rfl
    subst hcf
    simp only [WP.spec_ok]
    exact ahead_ok _ _ _ _ v1 v2
  · subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Ahead]

theorem skip_escape_spec (source : Slice U8) (pos : Usize) (context : Context) (named : Bool)
    (hp : pos.val < source.length) (hs : source.length + 2 ≤ Usize.max) :
    skip_escape source pos context named ⦃ r => Ahead source pos.val r ⦄ := by
  unfold skip_escape
  step as ⟨next, hn⟩
  split
  · step
    exact ahead_err _ _ _
  · step as ⟨esc, hesc⟩
    split
    · simp only [WP.spec_ok]
      exact ahead_ok _ _ _ _ (by scalar_tac) (by scalar_tac)
    · split
      · simp only [WP.spec_ok]
        exact ahead_ok _ _ _ _ (by scalar_tac) (by scalar_tac)
      · split
        · exact character_end_ahead source pos next named (by scalar_tac) (by scalar_tac) hs
        · split
          · step as ⟨i1, hi1⟩
            step with cursor.byte_at_val_spec as ⟨i2, h21, h22⟩
            split
            · next he =>
              have g := inside source i1 i2 _ h22 he (by decide)
              step as ⟨i3, hi3⟩
              exact ahead_ok _ _ _ _ (by scalar_tac) (by scalar_tac)
            · exact character_end_ahead source pos next named (by scalar_tac) (by scalar_tac) hs
          · exact character_end_ahead source pos next named (by scalar_tac) (by scalar_tac) hs

theorem skip_text_character_spec (source : Slice U8) (pos : Usize) (context : Context)
    (named : Bool) (hp : pos.val < source.length) (hs : source.length + 2 ≤ Usize.max) :
    skip_text_character source pos context named ⦃ r => Ahead source pos.val r ⦄ := by
  unfold skip_text_character
  step as ⟨byte, hbyte⟩
  have hget : source.val[pos.val]! = byte := by
    rw [hbyte]
    simp [List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (show pos.val < source.val.length by scalar_tac)]
  repeat' split
  all_goals first
    | exact brace_ahead source pos context hp (by
        rw [hget]
        first | (rw [‹byte = 125#u8›]; decide) | (rw [‹byte = 123#u8›]; decide))
    | exact skip_escape_spec source pos context named hp hs
    | (step as ⟨i, hi⟩
       exact ahead_ok _ _ _ _ (by scalar_tac) (by scalar_tac))
    | (step
       exact character_end_ahead source pos pos named (Nat.le_refl _) hp hs)
    | (step
       split
       · step
         exact ahead_err _ _ _
       · exact character_end_ahead source pos pos named (Nat.le_refl _) hp hs)

theorem scan_text_loop_spec (source : Slice U8) (context : Context) (pos : Usize) (named : Bool)
    (hs : source.length + 2 ≤ Usize.max) :
    scan_text_loop source context pos named ⦃ r =>
      ∀ e, r = .Ok e → e.val ≤ source.length ⦄ := by
  unfold scan_text_loop
  dsimp only
  split
  next hlt =>
    step with text_stops_spec source pos context named hlt hs
    split
    · simp only [WP.spec_ok]
      intro e he
      cases he
      scalar_tac
    · step with skip_text_character_spec source pos context named hlt hs as ⟨r, hr⟩
      step as ⟨cf, hcf⟩
      rcases r with v | err
      · obtain ⟨v1, v2⟩ := hr v rfl
        subst hcf
        exact scan_text_loop_spec source context v.1 v.2 hs
      · subst hcf
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  next =>
    step
    simp
termination_by source.length - pos.val
decreasing_by scalar_decr_tac

@[step]
theorem interpolation_spec (p : U8) : string.interpolation p ⦃ _ => True ⦄ := by
  unfold string.interpolation
  repeat (first | split | simp)

@[step]
theorem start_kind_spec (i : Interpolation) : start_kind i ⦃ _ => True ⦄ := by
  unfold start_kind
  split <;> simp

@[step]
theorem middle_kind_spec (i : Interpolation) : middle_kind i ⦃ _ => True ⦄ := by
  unfold middle_kind
  split <;> simp

@[step]
theorem end_kind_spec (i : Interpolation) : end_kind i ⦃ _ => True ⦄ := by
  unfold end_kind
  split <;> simp

@[step]
theorem with_part_spec (context : Context) (depth fields : Usize) (part : Part) :
    with_part context depth fields part ⦃ c => c.quote = context.quote ⦄ := by
  unfold with_part
  simp

def Quoted (state : Lexer compact) : Prop :=
  ∀ c ∈ state.contexts.val, c.quote ≠ 0#u8

theorem top_spec (state : Lexer compact) (hq : Quoted state) :
    top state ⦃ o => ∀ c, o = some c → c.quote ≠ 0#u8 ⦄ := by
  unfold top
  dsimp only
  split
  · simp
  · split
    · simp
    · step as ⟨i, hi⟩
      step as ⟨c, hc⟩
      intro c' h
      cases h
      rw [hc]
      exact hq _ (List.getElem_mem _)

theorem text_context_spec (state : Lexer compact) (hq : Quoted state) :
    text_context state ⦃ o => ∀ c, o = some c → c.quote ≠ 0#u8 ⦄ := by
  unfold text_context
  step with top_spec state hq as ⟨o, ho⟩
  split
  · simp
  · next c =>
    unfold outside_field
    step
    split
    · simp
    · simp only [WP.spec_ok]
      intro c' h
      cases h
      exact ho c rfl

theorem field_context_spec (state : Lexer compact) (hq : Quoted state) :
    field_context state ⦃ o => ∀ c, o = some c → c.quote ≠ 0#u8 ⦄ := by
  unfold field_context
  step with top_spec state hq as ⟨o, ho⟩
  split
  · simp
  · next c =>
    unfold at_field_level
    step
    split
    · split
      · simp only [WP.spec_ok]
        intro c' h
        cases h
        exact ho c rfl
      · simp
    · simp

@[step]
theorem strings_closed_spec (state : Lexer compact) : strings_closed state ⦃ _ => True ⦄ := by
  unfold strings_closed
  unfold top
  repeat (first | split | step | simp)

theorem quoted_set (v : alloc.vec.Vec Context) (i : Usize) (context : Context)
    (hq : ∀ c ∈ v.val, c.quote ≠ 0#u8) (hc : context.quote ≠ 0#u8) :
    ∀ c ∈ (v.set i context).val, c.quote ≠ 0#u8 := by
  intro c hm
  rw [alloc.vec.Vec.set_val_eq] at hm
  rcases List.mem_or_eq_of_mem_set hm with h | h
  · exact hq c h
  · rw [h]
    exact hc

theorem replace_top_spec (state : Lexer compact) (context : Context) (hq : Quoted state)
    (hc : context.quote ≠ 0#u8) :
    replace_top state context ⦃ st => ∃ v : alloc.vec.Vec Context,
      @Quoted compact { state with contexts := v } ∧ st = { state with contexts := v } ⦄ := by
  unfold replace_top
  dsimp only
  split
  · split
    · step as ⟨i, hi⟩
      step as ⟨x, back, hx, hback⟩
      subst hback
      exact ⟨_, quoted_set state.contexts i context hq hc, rfl⟩
    · simp only [WP.spec_ok]
      exact ⟨state.contexts, hq, rfl⟩
  · simp only [WP.spec_ok]
    exact ⟨state.contexts, hq, rfl⟩

theorem save_context_spec (state : Lexer compact) (context : Context) (hq : Quoted state)
    (hc : context.quote ≠ 0#u8) (hl : state.context_levels.val < 149) :
    save_context state context ⦃ st => ∃ (v : alloc.vec.Vec Context) (l : Usize),
      @Quoted compact { state with contexts := v, context_levels := l } ∧
      st = { state with contexts := v, context_levels := l } ⦄ := by
  unfold save_context
  dsimp only
  split
  · step as ⟨x, hx, hback⟩
    rcases x with ⟨x1, back⟩
    simp only at hx hback
    subst hback
    step as ⟨l, hl'⟩
    exact ⟨_, l, quoted_set state.contexts state.context_levels context hq hc, rfl⟩
  · step as ⟨v, hv⟩
    step as ⟨l, hl'⟩
    refine ⟨v, l, ?_, rfl⟩
    intro c hm
    show c.quote ≠ 0#u8
    have hm' : c ∈ v.val := hm
    rw [hv] at hm'
    rcases List.mem_append.mp hm' with h | h
    · exact hq c h
    · rw [List.mem_singleton.mp h]
      exact hc

theorem drop_context_spec (state : Lexer compact) :
    drop_context state ⦃ st => ∃ l : Usize, st = { state with context_levels := l } ⦄ := by
  unfold drop_context
  split
  · step as ⟨l, hl⟩
    exact ⟨l, rfl⟩
  · simp only [WP.spec_ok]
    exact ⟨state.context_levels, rfl⟩

end seedbed_python.lexer.interpolated_string
