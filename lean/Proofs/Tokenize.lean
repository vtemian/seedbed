import Proofs.Spec
import Proofs.Cursor
import Proofs.Keywords
import Proofs.Operator
import Proofs.Number
import Proofs.Name
import Proofs.String
import Proofs.InterpolatedString
open Aeneas Aeneas.Std Result
open seedbed_python.lexer.interpolated_string (Quoted)

namespace seedbed_python.lexer

def lastEnd (tokens : List token.Token) : Nat :=
  match tokens.getLast? with
  | none => 0
  | some t => t.range.«end».val

def Prefix (source : Slice U8) (tokens : List token.Token) (pos : Nat) : Prop :=
  InBounds source tokens ∧ Ordered tokens ∧ GapsAreSpaces source tokens ∧
  lastEnd tokens ≤ pos ∧ ∀ j, lastEnd tokens ≤ j → j < pos → source.val[j]! = 32#u8

def Book (state : Lexer) : Prop :=
  state.levels.val ≤ state.outer_indents.val.length ∧
  (state.levels.val = 0 → state.indent.val = 0) ∧
  (0 < state.levels.val → state.outer_indents.val[0]! = 0#usize)

def Inv (source : Slice U8) (state : Lexer) : Prop :=
  Book state ∧ state.pos.val ≤ source.length ∧ state.depth.val ≤ state.pos.val ∧
  state.tokens.val.length + state.levels.val ≤ 2 * state.pos.val ∧
  Prefix source state.tokens.val state.pos.val ∧ Quoted state

private theorem lastEnd_append (tokens : List token.Token) (t : token.Token) :
    lastEnd (tokens ++ [t]) = t.range.«end».val := by
  simp [lastEnd]

private theorem lastEnd_eq (tokens : List token.Token) (i : Nat) (h : i + 1 = tokens.length) :
    lastEnd tokens = (tokens[i]'(by rw [← h]; exact Nat.lt_succ_self i)).range.«end».val := by
  unfold lastEnd
  rw [List.getLast?_eq_getElem?]
  have hi : tokens.length - 1 = i := by rw [← h]; rfl
  rw [hi, List.getElem?_eq_getElem]

theorem prefix_push (source : Slice U8) (tokens : List token.Token) (pos : Nat)
    (kind : token.TokenKind) (start e : Usize)
    (hp : Prefix source tokens pos) (hs : start.val = pos) (he : pos ≤ e.val)
    (hl : e.val ≤ source.length) :
    Prefix source (tokens ++ [⟨kind, ⟨start, e⟩⟩]) e.val := by
  obtain ⟨hb, ho, ⟨hg1, hg2⟩, hle, hsp⟩ := hp
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact hb t ht
    · exact ⟨hs ▸ he, hl⟩
  · intro i h
    simp only [List.length_append, List.length_singleton] at h
    by_cases hi : i + 1 < tokens.length
    · rw [List.getElem_append_left (Nat.lt_of_succ_lt hi), List.getElem_append_left hi]
      exact ho i hi
    · have hi' : i + 1 = tokens.length := Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.not_lt.mp hi)
      rw [List.getElem_append_left (by rw [← hi']; exact Nat.lt_succ_self i)]
      rw [← lastEnd_eq tokens i hi']
      simp only [hi']
      simpa [hs] using hle
  · intro t ht j hj
    cases tokens with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at ht
      subst ht
      exact hsp j (by simp [lastEnd]) (hs ▸ hj)
    | cons a rest =>
      simp only [List.cons_append, List.head?_cons] at ht
      exact hg1 t (by simpa using ht) j hj
  · intro i h j hj1 hj2
    simp only [List.length_append, List.length_singleton] at h
    by_cases hi : i + 1 < tokens.length
    · rw [List.getElem_append_left (Nat.lt_of_succ_lt hi)] at hj1
      rw [List.getElem_append_left hi] at hj2
      exact hg2 i hi j hj1 hj2
    · have hi' : i + 1 = tokens.length := Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.not_lt.mp hi)
      rw [List.getElem_append_left (by rw [← hi']; exact Nat.lt_succ_self i)] at hj1
      simp only [hi'] at hj2
      rw [← lastEnd_eq tokens i hi'] at hj1
      exact hsp j hj1 (by simpa [hs] using hj2)
  · rw [lastEnd_append]
  · intro j hj1 hj2
    rw [lastEnd_append] at hj1
    exact absurd hj2 (Nat.not_lt.mpr hj1)

theorem prefix_skip (source : Slice U8) (tokens : List token.Token) (pos next : Nat)
    (hp : Prefix source tokens pos) (hle : pos ≤ next)
    (hsp : ∀ j, pos ≤ j → j < next → source.val[j]! = 32#u8) :
    Prefix source tokens next := by
  obtain ⟨hb, ho, hg, hl, hs⟩ := hp
  refine ⟨hb, ho, hg, Nat.le_trans hl hle, ?_⟩
  intro j hj1 hj2
  by_cases hj : j < pos
  · exact hs j hj1 hj
  · exact hsp j (Nat.not_lt.mp hj) hj2


@[step]
theorem push_spec (state : Lexer) (kind : token.TokenKind) (start e : Usize)
    (h : state.tokens.val.length < Usize.max) :
    push state kind start e ⦃ st => ∃ v : alloc.vec.Vec token.Token,
      v.val = state.tokens.val ++ [⟨kind, ⟨start, e⟩⟩] ∧ st = { state with tokens := v } ⦄ := by
  unfold push
  step as ⟨v, hv⟩
  exact ⟨v, hv, rfl⟩

@[step]
theorem emit_spec (state : Lexer) (kind : token.TokenKind) (e : Usize)
    (h : state.tokens.val.length < Usize.max) :
    emit state kind e ⦃ st => ∃ v : alloc.vec.Vec token.Token,
      v.val = state.tokens.val ++ [⟨kind, ⟨state.pos, e⟩⟩] ∧
      st = { state with tokens := v, pos := e, line_has_token := true } ⦄ := by
  unfold emit
  step as ⟨st1, v, hv, hst1⟩
  subst hst1
  exact ⟨v, hv, rfl⟩

theorem inv_token (source : Slice U8) (state st : Lexer) (kind : token.TokenKind)
    (hi : Inv source state) (hlt : state.pos.val < st.pos.val) (hle : st.pos.val ≤ source.length)
    (hd : st.depth.val ≤ state.depth.val + 1)
    (hv : st.tokens.val = state.tokens.val ++ [⟨kind, ⟨state.pos, st.pos⟩⟩])
    (hl : st.levels = state.levels) (hin : st.indent = state.indent)
    (ho : st.outer_indents = state.outer_indents)
    (hcx : st.contexts = state.contexts := by rfl) :
    Inv source st := by
  obtain ⟨⟨hb1, hb2, hb3⟩, hp, hdp, hc, hpre, hq⟩ := hi
  refine ⟨⟨?_, ?_, ?_⟩, hle, ?_, ?_, ?_, ?_⟩
  · rw [hl, ho]; exact hb1
  · rw [hl, hin]; exact hb2
  · rw [hl, ho]; exact hb3
  · scalar_tac
  · rw [hv, hl]
    simp only [List.length_append, List.length_singleton]
    scalar_tac
  · rw [hv]
    exact prefix_push source _ _ kind _ _ hpre rfl (Nat.le_of_lt hlt) hle
  · intro c hm
    rw [hcx] at hm
    exact hq c hm

theorem emit_inv (source : Slice U8) (base state : Lexer) (kind : token.TokenKind) (e : Usize)
    (hsize : 2 * source.length + 2 ≤ Usize.max) (hi : Inv source base)
    (hpos : state.pos = base.pos) (htok : state.tokens = base.tokens)
    (hl : state.levels = base.levels) (hin : state.indent = base.indent)
    (ho : state.outer_indents = base.outer_indents)
    (hd : state.depth.val ≤ base.depth.val + 1) (hlt : base.pos.val < e.val)
    (hle : e.val ≤ source.length) (hcx : state.contexts = base.contexts := by rfl) :
    emit state kind e ⦃ st => Inv source st ∧ base.pos.val < st.pos.val ⦄ := by
  have hlen : state.tokens.val.length < Usize.max := by
    obtain ⟨_, hp, _, hc, _⟩ := hi
    rw [htok]
    scalar_tac
  apply WP.spec_mono (emit_spec state kind e hlen)
  rintro st ⟨v, hv, rfl⟩
  exact ⟨inv_token source base _ kind hi hlt hle hd (by rw [hv, htok, hpos]) hl hin ho hcx, hlt⟩

theorem open_spec (source : Slice U8) (state : Lexer) (kind : token.TokenKind)
    (hsize : 2 * source.length + 2 ≤ Usize.max) (hi : Inv source state)
    (hp : state.pos.val < source.length) :
    «open» state kind ⦃ st => Inv source st ∧ state.pos.val < st.pos.val ⦄ := by
  have hi' := hi
  obtain ⟨_, _, hdp, _, _⟩ := hi'
  unfold «open»
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  exact emit_inv source state _ kind e hsize hi rfl rfl rfl rfl rfl
    (by simp only []; scalar_tac) (by scalar_tac) (by scalar_tac)

theorem close_spec (source : Slice U8) (state : Lexer) (kind : token.TokenKind)
    (hsize : 2 * source.length + 2 ≤ Usize.max) (hi : Inv source state)
    (hp : state.pos.val < source.length) :
    close state kind ⦃ r => match r with
      | .Ok st => Inv source st ∧ state.pos.val < st.pos.val
      | .Err _ => True ⦄ := by
  have hi' := hi
  obtain ⟨_, _, hdp, _, _⟩ := hi'
  unfold close
  split
  · simp
  · step as ⟨d, hd⟩
    step as ⟨e, he⟩
    step with emit_inv source state { state with depth := d } kind e hsize hi rfl rfl rfl rfl rfl
      (by scalar_tac) (by scalar_tac) (by scalar_tac) as ⟨st, hst1, hst2⟩
    exact ⟨hst1, hst2⟩

theorem lex_comment_spec (source : Slice U8) (state : Lexer)
    (hsize : 2 * source.length + 2 ≤ Usize.max) (hi : Inv source state)
    (hp : state.pos.val < source.length) :
    lex_comment source state ⦃ st => Inv source st ∧ state.pos.val < st.pos.val ⦄ := by
  have hi' := hi
  obtain ⟨_, _, _, _, _⟩ := hi'
  unfold lex_comment
  step as ⟨i, hi1⟩
  step as ⟨e, he1, he2⟩
  step as ⟨st1, v, hv, hst1⟩
  subst hst1
  exact ⟨inv_token source state _ token.TokenKind.Comment hi (show state.pos.val < e.val by scalar_tac)
    he2 (Nat.le_succ _) hv rfl rfl rfl, show state.pos.val < e.val by scalar_tac⟩

theorem lex_newline_spec (source : Slice U8) (state : Lexer)
    (hsize : 2 * source.length + 2 ≤ Usize.max) (hi : Inv source state)
    (hp : state.pos.val < source.length) :
    lex_newline source state ⦃ st => Inv source st ∧ state.pos.val < st.pos.val ⦄ := by
  have hi' := hi
  obtain ⟨_, _, _, _, _⟩ := hi'
  unfold lex_newline
  step as ⟨b, hb⟩
  split
  · step as ⟨i1, hi1⟩
    step with cursor.byte_at_val_spec as ⟨i2, hb1, hb2⟩
    split
    · next h10 =>
      have h1 : i1.val < source.length := by
        rcases Nat.lt_or_ge i1.val source.length with h1 | h1
        · exact h1
        · rw [hb2 h1] at h10
          exact absurd h10 (by decide)
      step as ⟨i3, hi3⟩
      split
      all_goals (try split)
      all_goals
        step as ⟨st1, v, hv, hst1⟩
        subst hst1
        exact ⟨inv_token source state _ _ hi (by scalar_tac) (by scalar_tac) (Nat.le_succ _) hv rfl rfl rfl,
          by scalar_tac⟩
    · split
      all_goals (try split)
      all_goals
        step as ⟨st1, v, hv, hst1⟩
        subst hst1
        exact ⟨inv_token source state _ _ hi (by scalar_tac) (by scalar_tac) (Nat.le_succ _) hv rfl rfl rfl,
          by scalar_tac⟩
  · step as ⟨i3, hi3⟩
    split
    all_goals (try split)
    all_goals
      step as ⟨st1, v, hv, hst1⟩
      subst hst1
      exact ⟨inv_token source state _ _ hi (by scalar_tac) (by scalar_tac) (Nat.le_succ _) hv rfl rfl rfl,
        by scalar_tac⟩

theorem fits_end (source : Slice U8) (pos e1 e2 : Usize) (second third : U8) (width : Usize)
    (hp : pos.val < source.length) (h1 : e1.val = pos.val + 1) (h2 : e2.val = pos.val + 2)
    (hs : source.length ≤ e1.val → second = 0#u8) (ht : source.length ≤ e2.val → third = 0#u8)
    (hf : Fits second third width) :
    pos.val < pos.val + width.val ∧ pos.val + width.val ≤ source.length := by
  obtain ⟨f1, f2, f3, f4⟩ := hf
  refine ⟨by scalar_tac, ?_⟩
  rcases Nat.lt_or_ge width.val 2 with hw | hw
  · scalar_tac
  · have g1 : e1.val < source.length := by
      rcases Nat.lt_or_ge e1.val source.length with g | g
      · exact g
      · exact absurd (hs g) (f3 hw)
    rcases Nat.lt_or_ge width.val 3 with hw3 | hw3
    · scalar_tac
    · have g2 : e2.val < source.length := by
        rcases Nat.lt_or_ge e2.val source.length with g | g
        · exact g
        · exact absurd (ht g) (f4 hw3)
      scalar_tac

theorem inv_contexts (source : Slice U8) (state st : Lexer) (hi : Inv source state)
    (hp : st.pos = state.pos) (hd : st.depth = state.depth) (ht : st.tokens = state.tokens)
    (hl : st.levels = state.levels) (hin : st.indent = state.indent)
    (ho : st.outer_indents = state.outer_indents) (hq : Quoted st) :
    Inv source st := by
  obtain ⟨⟨hb1, hb2, hb3⟩, hp1, hdp, hc, hpre, _⟩ := hi
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, hq⟩
  · rw [hl, ho]; exact hb1
  · rw [hl, hin]; exact hb2
  · rw [hl, ho]; exact hb3
  · rw [hp]; exact hp1
  · rw [hd, hp]; exact hdp
  · rw [ht, hl, hp]; exact hc
  · rw [ht, hp]; exact hpre

theorem inv_quoted (source : Slice U8) (state : Lexer) (hi : Inv source state) : Quoted state :=
  hi.2.2.2.2.2

theorem open_field_spec (source : Slice U8) (state : Lexer) (context : interpolated_string.Context)
    (hsize : 2 * source.length + 2 ≤ Usize.max) (hi : Inv source state)
    (hp : state.pos.val < source.length) (hc : context.quote ≠ 0#u8) :
    interpolated_string.open_field state context ⦃ r => match r with
      | .Ok st => Inv source st ∧ state.pos.val < st.pos.val
      | .Err _ => True ⦄ := by
  unfold interpolated_string.open_field
  split
  · simp
  · step as ⟨f, hf⟩
    step with open_spec source state _ hsize hi hp as ⟨st1, h1, h2⟩
    step as ⟨c, hc1⟩
    step with interpolated_string.replace_top_spec st1 c (inv_quoted source st1 h1)
      (by rw [hc1]; exact hc) as ⟨st2, v, hv, hst2⟩
    subst hst2
    exact ⟨inv_contexts source st1 _ h1 rfl rfl rfl rfl rfl rfl hv, h2⟩

theorem close_field_spec (source : Slice U8) (state : Lexer) (context : interpolated_string.Context)
    (hsize : 2 * source.length + 2 ≤ Usize.max) (hi : Inv source state)
    (hp : state.pos.val < source.length) (hc : context.quote ≠ 0#u8) :
    interpolated_string.close_field state context ⦃ r => match r with
      | .Ok st => Inv source st ∧ state.pos.val < st.pos.val
      | .Err _ => True ⦄ := by
  unfold interpolated_string.close_field
  step with close_spec source state _ hsize hi hp as ⟨r, hr⟩
  step as ⟨cf, hcf⟩
  rcases r with st1 | err
  · subst hcf
    obtain ⟨h1, h2⟩ := hr
    simp only []
    split
    · step as ⟨c, hc1⟩
      step with interpolated_string.replace_top_spec st1 c (inv_quoted source st1 h1)
        (by rw [hc1]; exact hc) as ⟨st2, v, hv, hst2⟩
      subst hst2
      exact ⟨inv_contexts source st1 _ h1 rfl rfl rfl rfl rfl rfl hv, h2⟩
    · step as ⟨f, hf⟩
      step as ⟨c, hc1⟩
      step with interpolated_string.replace_top_spec st1 c (inv_quoted source st1 h1)
        (by rw [hc1]; exact hc) as ⟨st2, v, hv, hst2⟩
      subst hst2
      exact ⟨inv_contexts source st1 _ h1 rfl rfl rfl rfl rfl rfl hv, h2⟩
  · subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem lex_string_end_spec (source : Slice U8) (state : Lexer)
    (context : interpolated_string.Context)
    (hsize : 2 * source.length + 2 ≤ Usize.max) (hi : Inv source state)
    (hp : state.pos.val < source.length)
    (ht : context.triple = true → state.pos.val + 2 < source.length) :
    interpolated_string.lex_string_end state context ⦃ r => match r with
      | .Ok st => Inv source st ∧ state.pos.val < st.pos.val
      | .Err _ => True ⦄ := by
  unfold interpolated_string.lex_string_end
  have tail : ∀ w : Usize, 1 ≤ w.val → state.pos.val + w.val ≤ source.length →
      ((do
        let width ← ok w
        let e ← state.pos + width
        let tk ← interpolated_string.end_kind context.interpolation
        let state1 ← emit state tk e
        let l ← interpolated_string.drop_context state1
        ok (core.result.Result.Ok l)) : Result (core.result.Result Lexer error.LexError)) ⦃ r => match r with
          | .Ok st => Inv source st ∧ state.pos.val < st.pos.val
          | .Err _ => True ⦄ := by
    intro w hw1 hw2
    step as ⟨e, he⟩
    step as ⟨tk⟩
    step with emit_inv source state state tk e hsize hi rfl rfl rfl rfl rfl (Nat.le_succ _)
      (by scalar_tac) (by scalar_tac) as ⟨st1, s1, s2⟩
    step with interpolated_string.drop_context_spec st1 as ⟨st2, l, hst2⟩
    subst hst2
    exact ⟨inv_contexts source st1 _ s1 rfl rfl rfl rfl rfl rfl (inv_quoted source st1 s1), s2⟩
  split
  · split
    · next htr =>
      have g := ht htr
      exact tail 3#usize (by simp) (by scalar_tac)
    · exact tail 1#usize (by simp) (by scalar_tac)
  · simp
  · simp
  · simp

theorem lex_text_spec (source : Slice U8) (state : Lexer) (context : interpolated_string.Context)
    (hsize : 2 * source.length + 2 ≤ Usize.max) (hi : Inv source state)
    (hp : state.pos.val < source.length) (hc : context.quote ≠ 0#u8) :
    interpolated_string.lex_text source state context ⦃ r => match r with
      | .Ok st => Inv source st ∧ state.pos.val < st.pos.val
      | .Err _ => True ⦄ := by
  unfold interpolated_string.lex_text
  step with interpolated_string.closes_val_spec source state.pos context hc hp (by scalar_tac)
    as ⟨b, hb⟩
  split
  · next h =>
    exact lex_string_end_spec source state context hsize hi hp (hb h).2
  · step with interpolated_string.opens_field_spec source state.pos context hp (by scalar_tac)
    split
    · exact open_field_spec source state context hsize hi hp hc
    · step
      split
      · exact close_field_spec source state context hsize hi hp hc
      · step with interpolated_string.scan_text_loop_spec source context state.pos false
          (by scalar_tac) as ⟨r, hr⟩
        step as ⟨cf, hcf⟩
        rcases r with e | err
        · subst hcf
          simp only []
          split
          · simp
          · step as ⟨tk⟩
            step with emit_inv source state state tk e hsize hi rfl rfl rfl rfl rfl (Nat.le_succ _)
              (by scalar_tac) (hr e rfl) as ⟨st, s1, s2⟩
            exact ⟨s1, s2⟩
        · subst hcf
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem start_tail (source : Slice U8) (state : Lexer) (context : interpolated_string.Context)
    (kind : interpolated_string.Interpolation) (e : Usize)
    (hsize : 2 * source.length + 2 ≤ Usize.max) (hi : Inv source state)
    (hl : state.context_levels.val < 149) (hc : context.quote ≠ 0#u8)
    (h1 : state.pos.val < e.val) (h2 : e.val ≤ source.length) :
    ((do
      let state1 ← interpolated_string.save_context state context
      let tk ← interpolated_string.start_kind kind
      let l ← emit state1 tk e
      ok (core.result.Result.Ok l)) : Result (core.result.Result Lexer error.LexError)) ⦃ r => match r with
        | .Ok st => Inv source st ∧ state.pos.val < st.pos.val
        | .Err _ => True ⦄ := by
  step with interpolated_string.save_context_spec state context (inv_quoted source state hi) hc hl
    as ⟨st1, v, l, hq, hst1⟩
  subst hst1
  step as ⟨tk⟩
  have hi1 := inv_contexts source state { state with contexts := v, context_levels := l } hi
    rfl rfl rfl rfl rfl rfl hq
  step with emit_inv source _ _ tk e hsize hi1 rfl rfl rfl rfl rfl (Nat.le_succ _) h1 h2
    as ⟨st, s1, s2⟩
  exact ⟨s1, s2⟩

theorem lex_string_start_spec (source : Slice U8) (state : Lexer) (quote_at : Usize)
    (kind : interpolated_string.Interpolation) (raw : Bool)
    (hsize : 2 * source.length + 2 ≤ Usize.max) (hi : Inv source state)
    (hl : state.pos.val ≤ quote_at.val) (hqa : quote_at.val < source.length)
    (hq : source.val[quote_at.val]! ≠ 0#u8) :
    interpolated_string.lex_string_start source state quote_at kind raw ⦃ r => match r with
      | .Ok st => Inv source st ∧ state.pos.val < st.pos.val
      | .Err _ => True ⦄ := by
  unfold interpolated_string.lex_string_start
  split
  · simp
  · next hlev =>
    have hlev' : state.context_levels.val < 149 := by
      simp [interpolated_string.MAX_NESTED_STRINGS] at hlev
      scalar_tac
    step as ⟨quote, hquote⟩
    have hq' : quote ≠ 0#u8 := by
      intro h0
      apply hq
      rw [← h0, hquote]
      simp [List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem (show quote_at.val < source.val.length by scalar_tac)]
    step as ⟨i, hi1⟩
    step with cursor.byte_at_val_spec as ⟨b1, h11, h12⟩
    split
    · step as ⟨i2, hi2⟩
      step with cursor.byte_at_val_spec as ⟨b2, h21, h22⟩
      split
      · next he2 =>
        have g := interpolated_string.inside source i2 b2 quote h22 (of_decide_eq_true he2) hq'
        step as ⟨e, he⟩
        refine start_tail source state _ kind e hsize hi hlev' ?_ (by scalar_tac) (by scalar_tac)
        exact hq'
      · simp only [Std.bind_ok]
        refine start_tail source state _ kind i hsize hi hlev' ?_ (by scalar_tac) (by scalar_tac)
        exact hq'
    · simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      refine start_tail source state _ kind i hsize hi hlev' ?_ (by scalar_tac) (by scalar_tac)
      exact hq'

theorem lex_colon_spec (source : Slice U8) (state : Lexer)
    (hsize : 2 * source.length + 2 ≤ Usize.max) (hi : Inv source state)
    (hp : state.pos.val < source.length) :
    interpolated_string.lex_colon source state ⦃ st =>
      Inv source st ∧ state.pos.val < st.pos.val ⦄ := by
  unfold interpolated_string.lex_colon
  step with interpolated_string.field_context_spec state (inv_quoted source state hi) as ⟨o, ho⟩
  split
  · step as ⟨i1, hi1⟩
    step with cursor.byte_at_val_spec as ⟨second, hs1, hs2⟩
    step with with_equal_spec second token.TokenKind.Colon token.TokenKind.ColonEqual 1#usize
      (by simp) as ⟨kind, width, hw⟩
    have g : state.pos.val + width.val ≤ source.length := by
      rcases hw with h | ⟨h, hn⟩
      · rw [h]
        scalar_tac
      · have g1 := interpolated_string.inside source i1 second _ hs2 hn (by decide)
        scalar_tac
    have g0 : 1 ≤ width.val := by
      rcases hw with h | ⟨h, hn⟩
      · rw [h]
        simp
      · scalar_tac
    step as ⟨e, he⟩
    step with emit_inv source state state kind e hsize hi rfl rfl rfl rfl rfl (Nat.le_succ _)
      (by scalar_tac) (by scalar_tac) as ⟨st, s1, s2⟩
    exact ⟨s1, s2⟩
  · next context =>
    step as ⟨e, he⟩
    step with emit_inv source state state token.TokenKind.Colon e hsize hi rfl rfl rfl rfl rfl
      (Nat.le_succ _) (by scalar_tac) (by scalar_tac) as ⟨st1, s1, s2⟩
    step as ⟨c, hc1⟩
    step with interpolated_string.replace_top_spec st1 c (inv_quoted source st1 s1)
      (by rw [hc1]; exact ho context rfl) as ⟨st2, v, hv, hst2⟩
    subst hst2
    exact ⟨inv_contexts source st1 _ s1 rfl rfl rfl rfl rfl rfl hv, s2⟩

theorem lex_exclamation_spec (source : Slice U8) (state : Lexer)
    (hsize : 2 * source.length + 2 ≤ Usize.max) (hi : Inv source state)
    (hp : state.pos.val < source.length) :
    interpolated_string.lex_exclamation source state ⦃ r => match r with
      | .Ok st => Inv source st ∧ state.pos.val < st.pos.val
      | .Err _ => True ⦄ := by
  unfold interpolated_string.lex_exclamation
  step as ⟨i1, hi1⟩
  step with cursor.byte_at_val_spec as ⟨second, hs1, hs2⟩
  split
  · next hn =>
    have g1 := interpolated_string.inside source i1 second _ hs2 hn (by decide)
    step as ⟨e, he⟩
    step with emit_inv source state state _ e hsize hi rfl rfl rfl rfl rfl (Nat.le_succ _)
      (by scalar_tac) (by scalar_tac) as ⟨st, s1, s2⟩
    exact ⟨s1, s2⟩
  · split
    · step with emit_inv source state state _ i1 hsize hi rfl rfl rfl rfl rfl (Nat.le_succ _)
        (by scalar_tac) (by scalar_tac) as ⟨st, s1, s2⟩
      exact ⟨s1, s2⟩
    · simp

theorem lex_closing_brace_spec (source : Slice U8) (state : Lexer)
    (hsize : 2 * source.length + 2 ≤ Usize.max) (hi : Inv source state)
    (hp : state.pos.val < source.length) :
    interpolated_string.lex_closing_brace state ⦃ r => match r with
      | .Ok st => Inv source st ∧ state.pos.val < st.pos.val
      | .Err _ => True ⦄ := by
  unfold interpolated_string.lex_closing_brace
  step with interpolated_string.field_context_spec state (inv_quoted source state hi) as ⟨o, ho⟩
  split
  · exact close_spec source state _ hsize hi hp
  · next context => exact close_field_spec source state context hsize hi hp (ho context rfl)

theorem lex_closing_bracket_spec (source : Slice U8) (state : Lexer) (kind : token.TokenKind)
    (hsize : 2 * source.length + 2 ≤ Usize.max) (hi : Inv source state)
    (hp : state.pos.val < source.length) :
    interpolated_string.lex_closing_bracket state kind ⦃ r => match r with
      | .Ok st => Inv source st ∧ state.pos.val < st.pos.val
      | .Err _ => True ⦄ := by
  unfold interpolated_string.lex_closing_bracket
  step with interpolated_string.field_context_spec state (inv_quoted source state hi) as ⟨o, ho⟩
  split
  · exact close_spec source state _ hsize hi hp
  · simp

theorem lex_operator_spec (source : Slice U8) (state : Lexer)
    (hsize : 2 * source.length + 2 ≤ Usize.max) (hi : Inv source state)
    (hp : state.pos.val < source.length) :
    lex_operator source state ⦃ r => match r with
      | .Ok st => Inv source st ∧ state.pos.val < st.pos.val
      | .Err _ => True ⦄ := by
  have hi' := hi
  obtain ⟨_, _, _, _, _⟩ := hi'
  unfold lex_operator
  step as ⟨b, hb⟩
  split
  all_goals try first
    | exact lex_closing_bracket_spec source state _ hsize hi hp
    | exact lex_closing_brace_spec source state hsize hi hp
    | exact lex_exclamation_spec source state hsize hi hp
    | (step with lex_colon_spec source state hsize hi hp as ⟨st, h1, h2⟩
       exact ⟨h1, h2⟩)
    | (step with open_spec source state _ hsize hi hp as ⟨st, h1, h2⟩
       exact ⟨h1, h2⟩)
  step as ⟨i1, hi1⟩
  step with cursor.byte_at_val_spec as ⟨second, hs1, hs2⟩
  step as ⟨i2, hi2⟩
  step with cursor.byte_at_val_spec as ⟨third, ht1, ht2⟩
  step with operator_spec b second third as ⟨o, ho⟩
  split
  · simp
  · next p =>
    obtain ⟨kind, width⟩ := p
    obtain ⟨g1, g2⟩ := fits_end source state.pos i1 i2 second third width hp hi1 hi2 hs2 ht2 ho
    step as ⟨i3, hi3⟩
    step with emit_inv source state state kind i3 hsize hi rfl rfl rfl rfl rfl (Nat.le_succ _)
      (by scalar_tac) (by scalar_tac) as ⟨st, h1, h2⟩
    exact ⟨h1, h2⟩

theorem lex_quoted_spec (source : Slice U8) (state : Lexer) (quote_at : Usize) (pf : U8)
    (hsize : 2 * source.length + 2 ≤ Usize.max) (hi : Inv source state)
    (hl : state.pos.val ≤ quote_at.val) (hqa : quote_at.val < source.length)
    (hq : source.val[quote_at.val]! ≠ 0#u8) :
    lex_quoted source state quote_at pf ⦃ r => match r with
      | .Ok st => Inv source st ∧ state.pos.val < st.pos.val
      | .Err _ => True ⦄ := by
  unfold lex_quoted
  step as ⟨o⟩
  split
  · step with string.lex_string_spec source state.pos quote_at pf hl hqa hq (by scalar_tac)
      as ⟨r, hr⟩
    rcases r with e | err
    · obtain ⟨h1, h2⟩ := hr e rfl
      step as ⟨cf, hcf⟩
      subst hcf
      step with emit_inv source state state _ e hsize hi rfl rfl rfl rfl rfl (Nat.le_succ _)
        h1 h2 as ⟨st, s1, s2⟩
      exact ⟨s1, s2⟩
    · step as ⟨cf, hcf⟩
      subst hcf
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · next p =>
    obtain ⟨kind, raw⟩ := p
    exact lex_string_start_spec source state quote_at kind raw hsize hi hl hqa hq

theorem lex_token_spec (source : Slice U8) (state : Lexer)
    (hsize : 2 * source.length + 2 ≤ Usize.max) (hi : Inv source state)
    (hp : state.pos.val < source.length) :
    lex_token source state ⦃ r => match r with
      | .Ok st => Inv source st ∧ state.pos.val < st.pos.val
      | .Err _ => True ⦄ := by
  have hi' := hi
  obtain ⟨_, _, _, _, _⟩ := hi'
  unfold lex_token
  step as ⟨byte, hbyte⟩
  step with string.scan_prefix_spec source state.pos (by scalar_tac) as ⟨quote_at, pf, hpr1, hpr2⟩
  step with cursor.byte_at_val_spec as ⟨qb, hqb1, hqb2⟩
  step with string.is_quote_spec as ⟨isq, hisq⟩
  split
  · next hq =>
    have hq0 := hisq hq
    have hqa : quote_at.val < source.length := by
      rcases Nat.lt_or_ge quote_at.val source.length with g | g
      · exact g
      · exact absurd (hqb2 g) hq0
    exact lex_quoted_spec source state quote_at pf hsize hi hpr1 hqa
      (by rw [← hqb1 hqa]; exact hq0)
  step
  split
  · step with name.lex_name_spec source state.pos hp as ⟨r, hr⟩
    rcases r with e | err
    · obtain ⟨h1, h2⟩ := hr e rfl
      step as ⟨cf, hcf⟩
      subst hcf
      step with keywords.keyword_spec source state.pos e (by scalar_tac) h2 as ⟨tk⟩
      step with emit_inv source state state _ e hsize hi rfl rfl rfl rfl rfl (Nat.le_succ _)
        h1 h2 as ⟨st, s1, s2⟩
      exact ⟨s1, s2⟩
    · step as ⟨cf, hcf⟩
      subst hcf
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · step with number.starts_number_spec source state.pos hp
    split
    · step with number.lex_number_spec source state.pos hp as ⟨r, hr⟩
      rcases r with e | err
      · obtain ⟨h1, h2⟩ := hr e rfl
        step as ⟨cf, hcf⟩
        subst hcf
        step with emit_inv source state state _ e hsize hi rfl rfl rfl rfl rfl (Nat.le_succ _)
          h1 h2 as ⟨st, s1, s2⟩
        exact ⟨s1, s2⟩
      · step as ⟨cf, hcf⟩
        subst hcf
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · split
      · step with lex_comment_spec source state hsize hi hp as ⟨st, s1, s2⟩
        exact ⟨s1, s2⟩
      · step
        split
        · step with lex_newline_spec source state hsize hi hp as ⟨st, s1, s2⟩
          exact ⟨s1, s2⟩
        · exact lex_operator_spec source state hsize hi hp

theorem save_indent_spec (state : Lexer)
    (h : state.levels.val ≤ state.outer_indents.val.length)
    (hm : state.levels.val + 1 < Usize.max) :
    save_indent state ⦃ st => ∃ (v : alloc.vec.Vec Usize) (l : Usize),
      l.val = state.levels.val + 1 ∧ l.val ≤ v.val.length ∧
      v.val[0]! = (if state.levels.val = 0 then state.indent else state.outer_indents.val[0]!) ∧
      st = { state with outer_indents := v, levels := l } ⦄ := by
  unfold save_indent
  dsimp only
  split
  next hlt =>
    step as ⟨x, hx, hback⟩
    rcases x with ⟨x1, back⟩
    simp only at hx hback
    subst hback
    step as ⟨l, hl⟩
    refine ⟨_, l, hl, ?_, ?_, rfl⟩
    · simp
      scalar_tac
    · by_cases h0 : state.levels.val = 0
      · have hpos : 0 < state.outer_indents.val.length := by scalar_tac
        simp [h0, hpos]
      · simp [h0]
  next hge =>
    step as ⟨v, hv⟩
    step as ⟨l, hl⟩
    refine ⟨v, l, hl, ?_, ?_, rfl⟩
    · rw [hv]
      simp
      scalar_tac
    · rw [hv]
      by_cases h0 : state.levels.val = 0
      · have hnil : state.outer_indents.val = [] := List.eq_nil_of_length_eq_zero (by scalar_tac)
        simp [h0, hnil]
      · have hpos : 0 < state.outer_indents.val.length := by scalar_tac
        simp only [h0, ite_false]
        rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
          List.getElem?_append_left hpos]

theorem restore_indent_spec (state : Lexer) (h0 : 0 < state.levels.val)
    (h : state.levels.val ≤ state.outer_indents.val.length) :
    restore_indent state ⦃ st => ∃ l : Usize, l.val + 1 = state.levels.val ∧
      st = { state with indent := state.outer_indents.val[l.val]!, levels := l } ⦄ := by
  unfold restore_indent
  split
  next he => exact absurd h0 (by scalar_tac)
  next he =>
    step as ⟨l, hl⟩
    step as ⟨x, hx⟩
    refine ⟨l, by scalar_tac, ?_⟩
    have hl' : l.val < state.outer_indents.val.length := by scalar_tac
    simp [hx, List.getElem?_eq_getElem hl']

theorem lex_dedents_loop_spec (source : Slice U8) (c : Nat) (state : Lexer) (width here : Usize)
    (hc : c < Usize.max) (hb : Book state) (hp : state.pos.val ≤ source.length)
    (hd : state.depth.val ≤ state.pos.val)
    (hn : state.tokens.val.length + state.levels.val ≤ c)
    (hpre : Prefix source state.tokens.val state.pos.val) (hat : here.val = state.pos.val) :
    lex_dedents_loop state width here ⦃ r => ∃ st : Lexer,
      r = (st.pos, st.depth, st.at_line_start, st.line_has_token, st.indent, st.outer_indents,
        st.levels, st.contexts, st.context_levels, st.tokens) ∧
      Book st ∧ st.pos = state.pos ∧ st.depth = state.depth ∧ st.contexts = state.contexts ∧
      st.tokens.val.length + st.levels.val ≤ c ∧ Prefix source st.tokens.val st.pos.val ∧
      st.indent.val ≤ width.val ⦄ := by
  unfold lex_dedents_loop
  split
  next hgt =>
    obtain ⟨hb1, hb2, hb3⟩ := hb
    have hl0 : 0 < state.levels.val := by
      rcases Nat.eq_zero_or_pos state.levels.val with h0 | h0
      · have := hb2 h0
        scalar_tac
      · exact h0
    have hz := hb3 hl0
    step with restore_indent_spec state hl0 hb1 as ⟨st1, l, hl, hst1⟩
    subst hst1
    step as ⟨st2, v, hv, hst2⟩
    subst hst2
    have hv' : v.val = state.tokens.val ++ [⟨token.TokenKind.Dedent, ⟨here, here⟩⟩] := hv
    have g1 : l.val ≤ state.outer_indents.val.length := by scalar_tac
    have g2 : l.val = 0 → (state.outer_indents.val[l.val]!).val = 0 := by
      intro h0
      rw [h0, hz]
      rfl
    have g4 : v.val.length + l.val ≤ c := by
      rw [hv']
      simp only [List.length_append, List.length_singleton]
      scalar_tac
    have g5 : Prefix source v.val state.pos.val := by
      rw [hv', ← hat]
      exact prefix_push source _ _ _ _ _ hpre hat (Nat.le_of_eq hat.symm) (hat ▸ hp)
    exact lex_dedents_loop_spec source c _ width here hc ⟨g1, g2, fun _ => hz⟩ hp hd g4 g5 hat
  next hle =>
    simp only [WP.spec_ok]
    exact ⟨state, rfl, hb, rfl, rfl, rfl, hn, hpre, by scalar_tac⟩
termination_by state.levels.val + (if state.indent.val > 0 then 1 else 0)
decreasing_by
  have hpos : state.indent.val > 0 := by scalar_tac
  simp only [hpos, ↓reduceIte]
  split <;> scalar_tac

theorem lex_dedents_spec (source : Slice U8) (c : Nat) (state : Lexer) (width here : Usize)
    (hc : c < Usize.max) (hb : Book state) (hp : state.pos.val ≤ source.length)
    (hd : state.depth.val ≤ state.pos.val)
    (hn : state.tokens.val.length + state.levels.val ≤ c)
    (hpre : Prefix source state.tokens.val state.pos.val) (hat : here.val = state.pos.val) :
    lex_dedents state width here ⦃ r => match r with
      | .Ok st => Book st ∧ st.pos = state.pos ∧ st.depth = state.depth ∧
        st.contexts = state.contexts ∧
        st.tokens.val.length + st.levels.val ≤ c ∧ Prefix source st.tokens.val st.pos.val
      | .Err _ => True ⦄ := by
  unfold lex_dedents
  step with lex_dedents_loop_spec source c state width here hc hb hp hd hn hpre hat as
    ⟨i, i1, b, b1, i2, v, i3, v1, i4, v2, st, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10,
      h1, h2, h3, h4, h5, h6, h7⟩
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  split
  · simp only [WP.spec_ok]
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · simp only [WP.spec_ok]

theorem inv_skip (source : Slice U8) (state st : Lexer) (hi : Inv source state)
    (hle : state.pos.val ≤ st.pos.val) (hl2 : st.pos.val ≤ source.length)
    (hsp : ∀ j, state.pos.val ≤ j → j < st.pos.val → source.val[j]! = 32#u8)
    (hd : st.depth = state.depth) (ht : st.tokens = state.tokens) (hl : st.levels = state.levels)
    (hin : st.indent = state.indent) (ho : st.outer_indents = state.outer_indents)
    (hcx : st.contexts = state.contexts := by rfl) :
    Inv source st := by
  obtain ⟨⟨hb1, hb2, hb3⟩, hp, hdp, hc, hpre, hq⟩ := hi
  refine ⟨⟨?_, ?_, ?_⟩, hl2, ?_, ?_, ?_, ?_⟩
  · rw [hl, ho]; exact hb1
  · rw [hl, hin]; exact hb2
  · rw [hl, ho]; exact hb3
  · rw [hd]; scalar_tac
  · rw [ht, hl]; scalar_tac
  · rw [ht]; exact prefix_skip source _ _ _ hpre hle hsp
  · intro c hm
    rw [hcx] at hm
    exact hq c hm

theorem lex_line_start_spec (source : Slice U8) (state : Lexer)
    (hsize : 2 * source.length + 2 ≤ Usize.max) (hi : Inv source state) :
    lex_line_start source state ⦃ r => match r with
      | .Ok st => Inv source st ∧ state.pos.val ≤ st.pos.val
      | .Err _ => True ⦄ := by
  have hi' := hi
  obtain ⟨⟨hb1, hb2, hb3⟩, hp, hd, hc, hpre, hq⟩ := hi'
  unfold lex_line_start
  step as ⟨e, he1, he2, he3, he4⟩
  step
  split
  · simp only [WP.spec_ok]
    exact ⟨hi, Nat.le_refl _⟩
  · step
    split
    · simp only [WP.spec_ok]
      exact ⟨hi, Nat.le_refl _⟩
    · split
      · simp only [WP.spec_ok]
        exact ⟨hi, Nat.le_refl _⟩
      · split
        · simp only [WP.spec_ok]
        · step as ⟨w, hw⟩
          have hpre' : Prefix source state.tokens.val e.val :=
            prefix_skip source _ _ _ hpre he1 he3
          split
          · next hgt =>
            step with save_indent_spec { state with pos := e } hb1 (by scalar_tac) as
              ⟨st1, v, l, hl, hlv, hv0, hst1⟩
            subst hst1
            step as ⟨st2, tv, htv, hst2⟩
            subst hst2
            simp only
            have htv' : tv.val = state.tokens.val ++ [⟨token.TokenKind.Indent, ⟨state.pos, e⟩⟩] := htv
            refine ⟨⟨⟨hlv, fun h => absurd h (by scalar_tac), fun _ => ?_⟩, he2, ?_, ?_, ?_, hq⟩, he1⟩
            · show v.val[0]! = 0#usize
              rw [hv0]
              by_cases h0 : state.levels.val = 0
              · have := hb2 h0
                simp only [h0, ↓reduceIte]
                scalar_tac
              · simp only [h0, ↓reduceIte]
                exact hb3 (by scalar_tac)
            · show state.depth.val ≤ e.val
              scalar_tac
            · show tv.val.length + l.val ≤ 2 * e.val
              rw [htv']
              simp only [List.length_append, List.length_singleton]
              scalar_tac
            · show Prefix source tv.val e.val
              rw [htv']
              exact prefix_push source _ _ _ _ _ hpre rfl he1 he2
          · next hle =>
            apply WP.spec_mono (lex_dedents_spec source (2 * e.val) { state with pos := e } w e
              (by scalar_tac) ⟨hb1, hb2, hb3⟩ he2 (by scalar_tac) (by scalar_tac) hpre' rfl)
            intro r hr
            rcases r with st | err
            · obtain ⟨g1, g2, g3, gc, g4, g5⟩ := hr
              have g2' : st.pos = e := g2
              have g3' : st.depth = state.depth := g3
              refine ⟨⟨g1, ?_, ?_, ?_, g5, ?_⟩, ?_⟩
              · rw [g2']; exact he2
              · rw [g2', g3']; scalar_tac
              · rw [g2']; exact g4
              · intro c hm
                have gc' : st.contexts = state.contexts := gc
                rw [gc'] at hm
                exact hq c hm
              · rw [g2']; exact he1
            · trivial

theorem lex_code_spec (source : Slice U8) (state : Lexer)
    (hsize : 2 * source.length + 2 ≤ Usize.max) (hi : Inv source state)
    (hp : state.pos.val < source.length) :
    lex_code source state ⦃ r => match r with
      | .Ok st => Inv source st ∧ state.pos.val < st.pos.val
      | .Err _ => True ⦄ := by
  have hi' := hi
  obtain ⟨_, _, _, _, _⟩ := hi'
  unfold lex_code
  split
  · split
    · step with lex_line_start_spec source state hsize hi as ⟨r, hr⟩
      rcases r with val | err
      · obtain ⟨hX, hv2⟩ := hr
        have hX' := hX
        obtain ⟨_, _, _, _, _⟩ := hX'
        step as ⟨cf, hcf⟩
        subst hcf
        step as ⟨i, hi1, hi2, hi3, hi4⟩
        split
        · next hlt =>
          have hinv := inv_skip source val { val with pos := i, at_line_start := false } hX hi1 hi2 hi3 rfl rfl rfl rfl rfl
          apply WP.spec_mono (lex_token_spec source _ hsize hinv hlt)
          intro r hr
          rcases r with st | err
          · have h2 : i.val < st.pos.val := hr.2
            exact ⟨hr.1, by scalar_tac⟩
          · trivial
        · next hge =>
          simp only [WP.spec_ok]
          exact ⟨inv_skip source val { val with pos := i, at_line_start := false } hX hi1 hi2 hi3 rfl rfl rfl rfl rfl, by scalar_tac⟩
      · step as ⟨cf, hcf⟩
        subst hcf
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · have hX := hi
      step as ⟨i, hi1, hi2, hi3, hi4⟩
      split
      · next hlt =>
        have hinv := inv_skip source state { state with pos := i, at_line_start := false } hX hi1 hi2 hi3 rfl rfl rfl rfl rfl
        apply WP.spec_mono (lex_token_spec source _ hsize hinv hlt)
        intro r hr
        rcases r with st | err
        · have h2 : i.val < st.pos.val := hr.2
          exact ⟨hr.1, by scalar_tac⟩
        · trivial
      · next hge =>
        simp only [WP.spec_ok]
        exact ⟨inv_skip source state { state with pos := i, at_line_start := false } hX hi1 hi2 hi3 rfl rfl rfl rfl rfl, by scalar_tac⟩
  · have hX := hi
    step as ⟨i, hi1, hi2, hi3, hi4⟩
    split
    · next hlt =>
      have hinv := inv_skip source state { state with pos := i } hX hi1 hi2 hi3 rfl rfl rfl rfl rfl
      apply WP.spec_mono (lex_token_spec source _ hsize hinv hlt)
      intro r hr
      rcases r with st | err
      · have h2 : i.val < st.pos.val := hr.2
        exact ⟨hr.1, by scalar_tac⟩
      · trivial
    · next hge =>
      simp only [WP.spec_ok]
      exact ⟨inv_skip source state { state with pos := i } hX hi1 hi2 hi3 rfl rfl rfl rfl rfl, by scalar_tac⟩

theorem lex_step_spec (source : Slice U8) (state : Lexer)
    (hsize : 2 * source.length + 2 ≤ Usize.max) (hi : Inv source state)
    (hp : state.pos.val < source.length) :
    lex_step source state ⦃ r => match r with
      | .Ok st => Inv source st ∧ state.pos.val < st.pos.val
      | .Err _ => True ⦄ := by
  unfold lex_step
  step with interpolated_string.text_context_spec state (inv_quoted source state hi) as ⟨o, ho⟩
  split
  · exact lex_code_spec source state hsize hi hp
  · next context => exact lex_text_spec source state context hsize hi hp (ho context rfl)

theorem wellFormed_of_prefix (source : Slice U8) (tokens : List token.Token) (e : Usize)
    (hp : Prefix source tokens source.length) (he : e.val = source.length) :
    WellFormed source (tokens ++ [⟨token.TokenKind.EndOfFile, ⟨e, e⟩⟩]) := by
  obtain ⟨h1, h2, h3, _, _⟩ := prefix_push source tokens source.length token.TokenKind.EndOfFile e e
    hp he (Nat.le_of_eq he.symm) (Nat.le_of_eq he)
  exact ⟨h1, h2, ⟨⟨token.TokenKind.EndOfFile, ⟨e, e⟩⟩, by simp, rfl, he, he⟩, h3⟩

theorem finish_spec (source : Slice U8) (state : Lexer)
    (hsize : 2 * source.length + 2 ≤ Usize.max) (hi : Inv source state)
    (hend : state.pos.val = source.length) :
    finish source state ⦃ r => match r with
      | .Ok tokens => WellFormed source tokens.val ∧ tokens.val.length ≤ 2 * source.length + 2
      | .Err _ => True ⦄ := by
  have hi' := hi
  obtain ⟨hb, hp, hd, hc, hpre, hq⟩ := hi'
  unfold finish
  step as ⟨r0⟩
  step as ⟨cf0, hcf0⟩
  rcases r0 with u | err0
  swap
  · subst hcf0
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  subst hcf0
  simp only []
  split
  · simp only [WP.spec_ok]
  · split
    · step as ⟨st1, v, hv, hst1⟩
      subst hst1
      have hv' : v.val = state.tokens.val ++
          [⟨token.TokenKind.Newline, ⟨Slice.len source, Slice.len source⟩⟩] := hv
      have hn : v.val.length + state.levels.val ≤ 2 * source.length + 1 := by
        rw [hv']
        simp only [List.length_append, List.length_singleton]
        scalar_tac
      have hq : Prefix source v.val state.pos.val := by
        rw [hv', hend]
        exact prefix_push source _ _ _ _ _ (hend ▸ hpre) (by scalar_tac) (by scalar_tac)
          (by scalar_tac)
      step with lex_dedents_spec source (2 * source.length + 1) { state with tokens := v } 0#usize
        (Slice.len source) (by scalar_tac) hb hp hd hn hq (by scalar_tac) as ⟨r, hr⟩
      rcases r with val | err
      · obtain ⟨g1, g2, g3, gc, g4, g5⟩ := hr
        have g2' : val.pos.val = source.length := by rw [g2]; exact hend
        step as ⟨cf, hcf⟩
        subst hcf
        step as ⟨st2, w, hw, hst2⟩
        subst hst2
        show WellFormed source w.val ∧ w.val.length ≤ 2 * source.length + 2
        rw [hw]
        refine ⟨wellFormed_of_prefix source _ _ (g2' ▸ g5) (by scalar_tac), ?_⟩
        simp only [List.length_append, List.length_singleton]
        scalar_tac
      · step as ⟨cf, hcf⟩
        subst hcf
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · step with lex_dedents_spec source (2 * source.length + 1) state 0#usize
        (Slice.len source) (by scalar_tac) hb hp hd (by scalar_tac) hpre (by scalar_tac) as ⟨r, hr⟩
      rcases r with val | err
      · obtain ⟨g1, g2, g3, gc, g4, g5⟩ := hr
        have g2' : val.pos.val = source.length := by rw [g2]; exact hend
        step as ⟨cf, hcf⟩
        subst hcf
        step as ⟨st2, w, hw, hst2⟩
        subst hst2
        show WellFormed source w.val ∧ w.val.length ≤ 2 * source.length + 2
        rw [hw]
        refine ⟨wellFormed_of_prefix source _ _ (g2' ▸ g5) (by scalar_tac), ?_⟩
        simp only [List.length_append, List.length_singleton]
        scalar_tac
      · step as ⟨cf, hcf⟩
        subst hcf
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem tokenize_loop_spec (source : Slice U8) (state : Lexer)
    (hsize : 2 * source.length + 2 ≤ Usize.max) (hi : Inv source state) :
    tokenize_loop source state ⦃ r => match r with
      | .Ok tokens => WellFormed source tokens.val ∧ tokens.val.length ≤ 2 * source.length + 2
      | .Err _ => True ⦄ := by
  have hi' := hi
  obtain ⟨_, _, _, _, _⟩ := hi'
  unfold tokenize_loop
  dsimp only
  split
  next hlt =>
    step with lex_step_spec source state hsize hi hlt as ⟨r, hr⟩
    rcases r with val | err
    · obtain ⟨hv1, hv2⟩ := hr
      step as ⟨cf, hcf⟩
      subst hcf
      exact tokenize_loop_spec source val hsize hv1
    · step as ⟨cf, hcf⟩
      subst hcf
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  next hge =>
    exact finish_spec source state hsize hi (by scalar_tac)
termination_by source.length - state.pos.val
decreasing_by scalar_decr_tac

theorem tokenize_count (source : Slice U8)
    (hsize : 2 * source.length + 2 ≤ Usize.max) :
    tokenize source ⦃ r =>
      match r with
      | .Ok tokens => WellFormed source tokens.val ∧ tokens.val.length ≤ 2 * source.length + 2
      | .Err _ => True ⦄ := by
  unfold tokenize
  apply tokenize_loop_spec source _ hsize
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  all_goals simp [InBounds, Ordered, lastEnd, Quoted]

theorem tokenize_well_formed (source : Slice U8)
    (hsize : 2 * source.length + 2 ≤ Usize.max) :
    tokenize source ⦃ r =>
      match r with
      | .Ok tokens => WellFormed source tokens.val
      | .Err _ => True ⦄ :=
  WP.spec_mono (tokenize_count source hsize) (fun r h => by
    cases r with
    | Ok tokens => exact h.1
    | Err _ => trivial)

theorem tokenize_total (source : Slice U8)
    (hsize : 2 * source.length + 2 ≤ Usize.max) :
    tokenize source ⦃ _ => True ⦄ :=
  WP.spec_mono (tokenize_well_formed source hsize) (fun _ _ => trivial)

end seedbed_python.lexer
