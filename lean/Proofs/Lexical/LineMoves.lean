import Proofs.Lexical.LineStart
import Proofs.Lexical.LineTokens
import Proofs.Lexical.StackLexOperator
import Proofs.Lexical.NumberCorrect
import Proofs.Lexical.Names
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Lines

variable {compact : Bool}

open Spec.Lexical Proofs.Lexical.Strings
open seedbed_python seedbed_python.lexer seedbed_python.parser
open Proofs.Lexical.Stacks (stack StackInv Moves Emitted emit_moves)

theorem ok_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) :
    ∃ v, m = ok v ∧ p v := by
  cases m with
  | ret v => exact ⟨v, rfl, (WP.spec_ok v).mp h⟩
  | vis i k => exact ((WP.spec_vis i k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

theorem moves_steps (state : Lexer compact) (r : core.result.Result (Lexer compact) error.LexError)
    (x : Except LexError (Spec.Tok × Stack)) (h : Moves state r x) (hi : IndentInv state) :
    Steps r (x.map (abs state).emit) := by
  rcases r with st | e <;> rcases x with e' | ⟨t, sk⟩
  · exact h.elim
  · obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hstack, hsi⟩ := h
    have hind : indentsOf st = indentsOf state := by simp only [indentsOf, h6, h7, h8]
    simp only [Except.map, Steps]
    refine ⟨?_, hsi, ?_⟩
    · simp only [abs, State.emit, State.mk.injEq]
      refine ⟨h2.symm, hind, hstack, h4, h5, ?_⟩
      simp only [specPacked, h3, List.map_append, List.map_cons, List.map_nil, specTok]
      rw [← h1, ← h2]
    · rw [IndentInv, hind, h7, h8]
      exact hi
  · exact h
  · exact h.elim

theorem map_pair (e : Except LexError Spec.Tok) (k : Stack) (g : Spec.Tok × Stack → State) :
    (e.map fun t => (t, k)).map g = e.map fun t => g (t, k) := by
  cases e <;> rfl

theorem is_quote_eq (byte : U8) :
    string.is_quote byte ⦃ b => b = (byte.val == 39 || byte.val == 34) ⦄ := by
  unfold string.is_quote
  simp only [u8_eq_iff]
  split
  · next h =>
    rw [WP.spec_ok, h]
    rfl
  · next h =>
    rw [WP.spec_ok]
    by_cases h2 : byte.val = 34 <;> simp_all

theorem is_line_end_eq (byte : U8) :
    cursor.is_line_end byte ⦃ b => b = line_end byte.val ⦄ := by
  unfold cursor.is_line_end
  simp only [u8_eq_iff, line_end_eq]
  split
  · next h =>
    rw [WP.spec_ok, h]
    rfl
  · next h =>
    rw [WP.spec_ok]
    by_cases h2 : byte.val = 13 <;> simp_all

theorem starts_name_eq (byte : U8) :
    name.starts_name byte ⦃ b => b = (0x80 ≤ byte.val || between 'a' 'z' byte.val ||
      between 'A' 'Z' byte.val || is '_' byte.val) ⦄ := by
  unfold name.starts_name
  split
  · next h =>
    rw [WP.spec_ok]
    have : 0x80 ≤ byte.val := by scalar_tac
    simp [this]
  · next h =>
    apply WP.spec_mono (name.is_name_start_eq byte)
    intro b hb
    have : ¬ 0x80 ≤ byte.val := by scalar_tac
    simp [hb, this]

theorem drop_getD_zero (w : List Nat) (a : Nat) : (w.drop a).getD 0 0 = w.getD a 0 := by
  simp

theorem head_any_eq (l : List Nat) (p : Nat → Bool) (h : p 0 = false) :
    l.head?.any p = p (l.getD 0 0) := by
  cases l <;> simp [h]

theorem starts_number_eq (source : Slice U8) (start : Usize) (h : start.val < source.length) :
    number.starts_number source start ⦃ b =>
      b = starts_number ((specSrc source).drop start.val) ⦄ := by
  rw [drop_cons_getD (specSrc source) start.val (by rw [specSrc_length]; exact h)]
  simp only [starts_number]
  rw [head_any_eq _ _ (by decide), drop_getD_zero]
  unfold number.starts_number
  step with index_getD source start h as ⟨first, hfirst⟩
  step with number.is_digit_eq first as ⟨b, hb⟩
  rw [← hfirst]
  split
  · next hbt =>
    rw [WP.spec_ok]
    simp_all [Model.dec_digit]
  · split
    · next h46 =>
      step as ⟨i, hi⟩
      step with name.byte_at_getD source i as ⟨i1, hi1⟩
      apply WP.spec_mono (number.is_digit_eq i1)
      intro b1 hb1
      have h46' : between '0' '9' 46 = false := by decide
      rw [hb1, hi1, hi]
      simp_all [Model.dec_digit, is]
    · next h46 =>
      rw [WP.spec_ok]
      have h46' : first.val ≠ 46 := fun e => h46 (UScalar.eq_of_val_eq e)
      simp_all [Model.dec_digit, is]

theorem starts_hash (x : Nat) (rest : List Nat) : starts "#" (x :: rest) = (x == 35) := by
  have e : ascii "#" = [35] := by decide
  simp only [starts, e, List.isPrefixOf, Bool.and_true]
  exact Proofs.Lexical.Middles.nat_beq_comm 35 x

theorem opening_some (w : List Nat) :
    (opening w).isSome = (w.getD 0 0 == 39 || w.getD 0 0 == 34) := by
  rcases w with _ | ⟨x, rest⟩
  · rfl
  · by_cases hq : x = 39 ∨ x = 34
    · rw [opening_eq x hq rest]
      rcases hq with rfl | rfl <;> rfl
    · have hn : string_quote.longest (x :: rest) = none := by
        rw [Re.longest_eq_none]
        intro m _
        cases hc : string_quote.accepts ((x :: rest).take m)
        · rfl
        · obtain ⟨y, hy, hu | hu⟩ := sq_accepts _ hc <;>
            rcases m with _ | m <;> simp at hu <;> exact absurd (hu.1 ▸ hy) hq
      simp only [opening, hn, List.getD_cons_zero]
      simp_all

theorem starts_quoted_eq (s : List Nat) (i : Nat) :
    starts_quoted s i = (s.getD (i + (string_prefix (s.drop i)).length) 0 == 39 ||
      s.getD (i + (string_prefix (s.drop i)).length) 0 == 34) := by
  rw [starts_quoted, opening_some, drop_getD_zero]

theorem identifiers_ok (s : List Nat) (i : Nat) (t : Spec.Tok) (h : identifiers s i = .ok t) :
    t = ⟨name_kind ((s.drop i).take (t.stop - i)), i, t.stop⟩ := by
  unfold identifiers at h
  dsimp only at h
  split at h
  · cases h
  · simp only [Except.ok.injEq] at h
    subst h
    simp

theorem numbers_ok (s : List Nat) (i : Nat) (t : Spec.Tok) (h : numbers s i = .ok t) :
    t = ⟨.Number, i, t.stop⟩ := by
  unfold numbers at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · simp only [Except.ok.injEq] at h
      subst h
      rfl

theorem name_moves (source : Slice U8) (state : Lexer compact) (hs : StackInv state)
    (hroom : state.tokens.val.length < Usize.max) (hlt : state.pos.val < source.length) :
    (do
      let r ← name.lex_name source state.pos
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let tk ← keywords.keyword source state.pos val
        let l ← emit state tk val
        ok (core.result.Result.Ok (), l)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame error.LexError) residual
        ok (r1, state))
      ⦃ r => Moves state (afterLex r) ((identifiers (specSrc source) state.pos.val).map
        fun t => (t, stack state)) ⦄ := by
  step with WP.spec_and (name.lex_name_eq source state.pos hlt) (name.lex_name_spec source state.pos hlt)
    as ⟨r, hr, hb⟩
  step as ⟨cf, hcf⟩
  rcases r with e | x
  · rw [cf_of_ok _ cf hcf]
    obtain ⟨h1, h2⟩ := hb e rfl
    dsimp only
    step with keywords.keyword_spec_eq source state.pos e h1 h2 as ⟨tk, htk⟩
    step with emit_moves state tk e hs hroom as ⟨st, hst⟩
    cases hid : identifiers (specSrc source) state.pos.val with
    | error y => simp [hid, specEnd, Except.map] at hr
    | ok t =>
      simp only [hid, specEnd, Except.map, Except.ok.injEq] at hr
      have ht := identifiers_ok _ _ t hid
      simp only [Except.map]
      rw [ht, ← hr, ← htk]
      exact hst
  · rw [cf_of_err _ cf hcf]
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Std.bind_tc_ok, Std.bind_ok, WP.spec_ok]
    cases hid : identifiers (specSrc source) state.pos.val with
    | ok t => simp [hid, specEnd, Except.map] at hr
    | error y =>
      simp only [hid, specEnd, Except.map, Except.error.injEq] at hr
      exact hr

theorem number_moves (source : Slice U8) (state : Lexer compact) (hs : StackInv state)
    (hroom : state.tokens.val.length < Usize.max) (hlt : state.pos.val < source.length)
    (hn : number.starts_number source state.pos = ok true) :
    (do
      let r ← number.lex_number source state.pos
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let l ← emit state token.TokenKind.Number val
        ok (core.result.Result.Ok (), l)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame error.LexError) residual
        ok (r1, state))
      ⦃ r => Moves state (afterLex r) ((numbers (specSrc source) state.pos.val).map
        fun t => (t, stack state)) ⦄ := by
  step with number.lex_number_eq source state.pos hlt hn as ⟨r, hr⟩
  step as ⟨cf, hcf⟩
  rcases r with e | x
  · rw [cf_of_ok _ cf hcf]
    dsimp only
    step with emit_moves state .Number e hs hroom as ⟨st, hst⟩
    cases hid : numbers (specSrc source) state.pos.val with
    | error y => simp [hid, specEnd, Except.map] at hr
    | ok t =>
      simp only [hid, specEnd, Except.map, Except.ok.injEq] at hr
      have ht := numbers_ok _ _ t hid
      simp only [Except.map]
      rw [ht, ← hr]
      exact hst
  · rw [cf_of_err _ cf hcf]
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Std.bind_tc_ok, Std.bind_ok, WP.spec_ok]
    cases hid : numbers (specSrc source) state.pos.val with
    | ok t => simp [hid, specEnd, Except.map] at hr
    | error y =>
      simp only [hid, specEnd, Except.map, Except.error.injEq] at hr
      exact hr

end Proofs.Lexical.Lines
