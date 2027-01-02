import Proofs.Lexical.LineStep
import Proofs.Lexical.StartState
import Proofs.Lexical.SourceText
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Lines

variable {compact : Bool}

open Spec.Lexical
open seedbed_python seedbed_python.lexer seedbed_python.parser
open Proofs.Lexical.Stacks (stack StackInv depth_stack strings_closed_eq)

theorem last_drop (s : List Nat) (k : Nat) :
    (s.drop k).getLast? = if k < s.length then some (s.getD (s.length - 1) 0) else none := by
  split
  next h =>
    rw [List.getLast?_eq_getElem?, List.getElem?_drop, List.length_drop,
      List.getD_eq_getElem?_getD]
    have e : k + (s.length - k - 1) = s.length - 1 := by scalar_tac
    rw [e, List.getElem?_eq_getElem (by scalar_tac)]
    rfl
  next h =>
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    rfl

theorem ends_inside_eq (source : Slice U8) :
    ends_inside_a_line source ⦃ b =>
      b = implicit_terminator ((specSrc source).drop (text_start (specSrc source))) ⦄ := by
  have hw : encoding.BYTE_ORDER_MARK_WIDTH.val = 3 := by simp [encoding.BYTE_ORDER_MARK_WIDTH]
  unfold ends_inside_a_line implicit_terminator
  step with has_bom_eq source as ⟨b, hb⟩
  rw [last_drop, specSrc_length]
  cases b
  · rw [text_start_none _ hb.symm]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    split
    next hgt =>
      step as ⟨i, hi⟩
      step with index_getD source i (by scalar_tac) as ⟨x, hx⟩
      step with is_line_end_eq x as ⟨c, hc⟩
      have g : 0 < source.length := by scalar_tac
      have g2 : i.val = source.length - 1 := by scalar_tac
      simp only [g, ↓reduceIte, Option.any_some, hc, hx, g2]
      cases line_end ((specSrc source).getD (source.length - 1) 0) <;> rfl
    next hgt =>
      have g : ¬ 0 < source.length := by scalar_tac
      simp only [g, ↓reduceIte, WP.spec_ok]
      rfl
  · rw [text_start_bom _ hb.symm]
    simp only [↓reduceIte, bind_ok]
    split
    next hgt =>
      step as ⟨i, hi⟩
      step with index_getD source i (by scalar_tac) as ⟨x, hx⟩
      step with is_line_end_eq x as ⟨c, hc⟩
      have g : 3 < source.length := by scalar_tac
      have g2 : i.val = source.length - 1 := by scalar_tac
      simp only [g, ↓reduceIte, Option.any_some, hc, hx, g2]
      cases line_end ((specSrc source).getD (source.length - 1) 0) <;> rfl
    next hgt =>
      have g : ¬ 3 < source.length := by scalar_tac
      simp only [g, ↓reduceIte, WP.spec_ok]
      rfl

theorem endmarker_ok (s : List Nat) (st : State) (h1 : open_string_at_end st.stack = none)
    (h2 : implicit_joining st.stack = false) :
    endmarker_token s st = .ok (st.toks ++
      (if st.line_has_token || implicit_terminator (s.drop (text_start s)) then
        [⟨logical_lines st.stack st.line_has_token, s.length, s.length⟩] else []) ++
      dedents_at_end st.indents s.length ++ [⟨.EndOfFile, s.length, s.length⟩]) := by
  unfold endmarker_token
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]

theorem dedents_length (st : Lexer compact) (hi : IndentInv st) (n : Nat) :
    (dedents_at_end (indentsOf st) n).length = st.levels.val := by
  have hsplit : indentsOf st = (indentsOf st).dropLast ++ [Column.zero] :=
    (List.dropLast_append_getLast? Column.zero hi.2.1).symm
  have hlen := indents_length st hi
  have h2 := hi.2.2
  generalize (indentsOf st).dropLast = l at hsplit h2
  obtain ⟨-, -, i3⟩ := zero_split l h2
  unfold dedents_at_end
  rw [hsplit, i3, List.length_map]
  rw [hsplit, List.length_append, List.length_singleton] at hlen
  scalar_tac

theorem finish_eq (source : Slice U8) (state : Lexer compact) (hinv : Inv source state)
    (hs : StackInv state) (hi : IndentInv state) (hsize : 2 * source.length + 2 ≤ Usize.max) :
    finish source state ⦃ r => specPackedResult r = endmarker_token (specSrc source) (abs state) ⦄ := by
  obtain ⟨_, hp0, _, hc0, _⟩ := hinv
  have hL : (Slice.len source).val = (specSrc source).length := by
    rw [specSrc_length]
    simp
  have hj : implicit_joining (stack state) = decide (0 < state.depth.val) := by
    simp only [implicit_joining, depth_stack state hs]
  unfold finish
  step with strings_closed_eq state hs.2.2.1 as ⟨r0, hr0⟩
  step as ⟨cf, hcf⟩
  rcases r0 with u | e
  · rw [cf_of_ok _ cf hcf]
    simp only at hr0
    dsimp only
    split
    next hd =>
      have g : 0 < state.depth.val := by scalar_tac
      unfold endmarker_token
      rw [show (abs state).stack = stack state from rfl, ← hr0]
      simp only [hj, g, decide_true, ↓reduceIte, WP.spec_ok, specPackedResult, specErr, hL]
    next hd =>
      have g : state.depth.val = 0 := by scalar_tac
      rw [endmarker_ok _ _ hr0.symm (by rw [show (abs state).stack = stack state from rfl, hj, g]; rfl)]
      refine WP.spec_bind (Pₘ := fun st1 : Lexer compact => ∃ v : packed.PackedTokens,
        st1 = { state with tokens := v } ∧ v.val.length ≤ state.tokens.val.length + 1 ∧
        specPacked v = specPacked state.tokens ++
          (if state.line_has_token ||
            implicit_terminator ((specSrc source).drop (text_start (specSrc source))) then
            [⟨logical_lines (stack state) state.line_has_token, (specSrc source).length,
              (specSrc source).length⟩] else [])) ?_ ?_
      · have hk := logical_eq state hs
        split
        next hl =>
          step with push_spec state token.TokenKind.Newline (Slice.len source) (Slice.len source)
            (by scalar_tac) as ⟨st1, v, hv, hst1⟩
          refine ⟨v, hst1, by simp [hv], ?_⟩
          rw [hl] at hk
          simp only [g, and_self, ↓reduceIte] at hk
          simp only [hl, Bool.true_or, ↓reduceIte, hk, specPacked, hv, List.map_append,
            List.map_cons, List.map_nil, specTok, hL]
        next hl =>
          have hl' : state.line_has_token = false := by simpa using hl
          rw [hl'] at hk
          simp only [g, Bool.false_eq_true, and_false, ↓reduceIte] at hk
          step with ends_inside_eq source as ⟨b, hb⟩
          split
          next hb1 =>
            step with push_spec state token.TokenKind.NonLogicalNewline (Slice.len source)
              (Slice.len source) (by scalar_tac) as ⟨st1, v, hv, hst1⟩
            refine ⟨v, hst1, by simp [hv], ?_⟩
            rw [← hb, hb1]
            simp only [hl', Bool.or_true, ↓reduceIte, hk, specPacked, hv, List.map_append,
              List.map_cons, List.map_nil, specTok, hL]
          next hb1 =>
            have hb2 : b = false := by simpa using hb1
            simp only [WP.spec_ok]
            refine ⟨state.tokens, rfl, Nat.le_succ _, ?_⟩
            rw [← hb, hb2, hl']
            simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      · rintro st1 ⟨v, rfl, hvlen, hv⟩
        step with indentation.zero_column_spec as ⟨c, hc1, hc2⟩
        have hz : colOf c = Column.zero := by
          simp only [colOf, Column.zero, hc1, hc2]
        step with lex_dedents_zero { state with tokens := v } c (Slice.len source) hz hs hi
          (by show v.val.length + state.levels.val < Usize.max; scalar_tac) as ⟨r1, val, hr1⟩
        rcases r1 with _ | e
        · obtain ⟨hab, -, -⟩ := hr1
          step as ⟨cf1, hcf1⟩
          rw [cf_of_ok _ cf1 hcf1]
          dsimp only
          have hvt : specPacked val.tokens =
              specPacked v ++ dedents_at_end (indentsOf state) (Slice.len source).val :=
            congrArg State.toks hab
          have hroom2 : val.tokens.val.length < Usize.max := by
            have h1 : val.tokens.val.length = v.val.length + state.levels.val := by
              have h2 := congrArg List.length hvt
              unfold specPacked at h2
              rw [List.length_map, List.length_append, List.length_map,
                dedents_length state hi] at h2
              exact h2
            scalar_tac
          step with push_spec val token.TokenKind.EndOfFile (Slice.len source) (Slice.len source)
            hroom2 as ⟨st2, w, hw, hst2⟩
          subst hst2
          rw [hL] at hvt
          have hwt : specPacked w = specPacked val.tokens ++
              [⟨.EndOfFile, (specSrc source).length, (specSrc source).length⟩] := by
            simp only [specPacked, hw, List.map_append, List.map_cons, List.map_nil, specTok, hL]
          simp only [specPackedResult]
          rw [hwt, hvt, hv]
          rfl
        · exact hr1.elim
  · rw [cf_of_err _ cf hcf]
    simp only at hr0
    unfold endmarker_token
    rw [show (abs state).stack = stack state from rfl, ← hr0]
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Std.bind_tc_ok, WP.spec_ok, specPackedResult]

theorem tokenize_loop_eq (source : Slice U8) (state : Lexer compact) (fuel : Nat)
    (hinv : Inv source state) (hs : StackInv state) (hi : IndentInv state)
    (hsize : 2 * source.length + 2 ≤ Usize.max) (hf : source.length - state.pos.val ≤ fuel) :
    scan_loop source state ⦃ r =>
      specPackedResult r = Spec.Lexical.run (specSrc source) fuel (abs state) ⦄ := by
  have hp0 := hinv.2.1
  unfold scan_loop
  dsimp only
  split
  next hlt =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by scalar_tac⟩
    have g : (abs state).pos < (specSrc source).length := by
      rw [specSrc_length]
      exact (by scalar_tac : state.pos.val < source.length)
    rw [Spec.Lexical.run]
    simp only [g, ↓reduceIte]
    step with WP.spec_and (lex_step_spec source state hsize hinv (by scalar_tac))
      (lex_step_eq source state hinv hs hi hsize (by scalar_tac)) as ⟨r, val, hr1, hr2⟩
    step as ⟨cf, hcf⟩
    generalize hx : Spec.Lexical.step (specSrc source) (abs state) = x at hr2 ⊢
    rcases r with _ | e
    · rw [cf_of_ok _ cf hcf]
      rcases x with e' | sp
      · exact hr2.elim
      obtain ⟨hab, hsv, hiv⟩ := hr2
      obtain ⟨hinv', hlt'⟩ := hr1
      have hp1 := hinv'.2.1
      simp only [Except.bind]
      rw [← hab]
      exact tokenize_loop_eq source val f hinv' hsv hiv hsize (by scalar_tac)
    · rw [cf_of_err _ cf hcf]
      rcases x with e' | sp
      · simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, Std.bind_tc_ok, WP.spec_ok, specPackedResult, Except.bind]
        rw [hr2]
      · exact hr2.elim
  next hge =>
    have g : ¬ (abs state).pos < (specSrc source).length := by
      rw [specSrc_length]
      exact (by scalar_tac : ¬ state.pos.val < source.length)
    have hr : Spec.Lexical.run (specSrc source) fuel (abs state) =
        endmarker_token (specSrc source) (abs state) := by
      cases fuel with
      | zero => rfl
      | succ f =>
        rw [Spec.Lexical.run]
        simp only [g, ↓reduceIte]
    rw [hr]
    exact finish_eq source state hinv hs hi hsize
termination_by source.length - state.pos.val
decreasing_by scalar_decr_tac

theorem scan_correct (compact : Bool) (source : Slice U8) (hsize : 2 * source.length + 2 ≤ Usize.max) :
    scan compact source ⦃ r => specPackedResult r = (match encodings (specSrc source) with
      | some e => .error e
      | none => Spec.Lexical.run (specSrc source) (specSrc source).length (start (specSrc source))) ⦄ := by
  unfold scan
  step with WP.spec_and (start_state_spec compact source) (start_state_eq compact source)
    as ⟨r, h1, h2⟩
  step as ⟨cf, hcf⟩
  generalize hx : encodings (specSrc source) = x at h2 ⊢
  rcases r with st | e
  · rw [cf_of_ok _ cf hcf]
    rcases x with _ | e'
    · obtain ⟨hab, hs, hi⟩ := h2
      dsimp only
      rw [← hab]
      exact tokenize_loop_eq source st _ h1 hs hi hsize
        (by rw [specSrc_length]; exact Nat.sub_le _ _)
    · exact h2.elim
  · rw [cf_of_err _ cf hcf]
    rcases x with _ | e'
    · exact h2.elim
    · simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_tc_ok, WP.spec_ok, specPackedResult]
      rw [h2]

theorem tokenize_packed_correct (source : Slice U8) (hsize : 2 * source.length + 2 ≤ Usize.max) :
    tokenize_packed source ⦃ r => specPackedResult r = Spec.Lexical.tokens (specSrc source) ⦄ := by
  unfold tokenize_packed Spec.Lexical.tokens
  step with check_text_eq source as ⟨r, hr⟩
  step as ⟨cf, hcf⟩
  rcases r with u | e
  · rw [cf_of_ok _ cf hcf]
    simp only [specCheck] at hr
    rw [← hr]
    exact scan_correct true source hsize
  · rw [cf_of_err _ cf hcf]
    simp only [specCheck] at hr
    rw [← hr]
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Std.bind_tc_ok, WP.spec_ok, specPackedResult]

theorem tokenize_correct (source : Slice U8) (hsize : 2 * source.length + 2 ≤ Usize.max) :
    tokenize source ⦃ r => specResult r = Spec.Lexical.tokens (specSrc source) ⦄ := by
  unfold tokenize Spec.Lexical.tokens
  step with check_text_eq source as ⟨r, hr⟩
  step as ⟨cf, hcf⟩
  rcases r with u | e
  · rw [cf_of_ok _ cf hcf]
    simp only [specCheck] at hr
    rw [← hr]
    dsimp only
    step with WP.spec_and (scan_correct false source hsize) (scan_count false source hsize)
      as ⟨r1, h1, h2⟩
    step as ⟨cf1, hcf1⟩
    rcases r1 with p | e
    · rw [cf_of_ok _ cf1 hcf1]
      step with packed.into_tokens_spec p (Nat.le_trans h2.2 hsize) as ⟨v, hv⟩
      simp only [specResult, specToks, hv]
      exact h1
    · rw [cf_of_err _ cf1 hcf1]
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_tc_ok, WP.spec_ok, specResult]
      exact h1
  · rw [cf_of_err _ cf hcf]
    simp only [specCheck] at hr
    rw [← hr]
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Std.bind_tc_ok, WP.spec_ok, specResult]

theorem tokenize_packed_expanded (source : Slice U8) (hsize : 2 * source.length + 2 ≤ Usize.max) :
    (do
      let r ← tokenize_packed source
      expandTokens r) ⦃ v => specResult v = Spec.Lexical.tokens (specSrc source) ⦄ := by
  step with WP.spec_and (tokenize_packed_correct source hsize) (tokenize_packed_count source hsize)
    as ⟨r, hr, hc⟩
  rw [← hr]
  apply expandTokens_spec
  cases r with
  | Ok _ => exact Nat.le_trans hc.2 hsize
  | Err _ => trivial

theorem tokenize_packed_eq (source : Slice U8) (hsize : 2 * source.length + 2 ≤ Usize.max) :
    (do
      let r ← tokenize_packed source
      expandTokens r) = tokenize source := by
  obtain ⟨r, hr, h⟩ := ok_of_spec (tokenize_packed_expanded source hsize)
  obtain ⟨v, hv, h'⟩ := ok_of_spec (tokenize_correct source hsize)
  rw [hr, hv, specResult_injective r v (h.trans h'.symm)]

end Proofs.Lexical.Lines
