import Proofs.Lexical.StackEnd
import Proofs.Lexical.StringLex
import Proofs.Lexical.StringStart
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Stacks

variable {compact : Bool}

open Spec.Lexical seedbed_python seedbed_python.lexer seedbed_python.lexer.interpolated_string
  Proofs.Lexical.Middles seedbed_python.parser Proofs.Lexical.Strings

theorem code_all (state : Lexer compact) (hs : StackInv state) (hcode : text_mode (stack state) = none) :
    ∀ d ∈ live state, d.part = .Field := by
  intro d hd
  cases hL : live state with
  | nil => rw [hL] at hd; cases hd
  | cons c cs =>
    rw [hL] at hd
    rcases List.mem_cons.1 hd with h | h
    · subst h
      exact code_top state hs hcode d (by rw [hL]; rfl)
    · exact (top_ctx state hs c cs hL).2.2.1 d h

theorem start_tail (state : Lexer compact) (c : Context) (e : Usize) (hs : StackInv state)
    (hcode : text_mode (stack state) = none) (hroom : state.tokens.val.length < Usize.max)
    (hl : state.context_levels.val < 149) (hc : c.depth = state.depth) (hf : c.fields.val = 0)
    (hp : c.part = .Text) (hq : c.quote.val = 39 ∨ c.quote.val = 34) :
    ((do
      let state1 ← save_context state c
      let tk ← interpolated_string.start_kind c.interpolation
      let l ← emit state1 tk e
      ok (core.result.Result.Ok (), l)) : Result (core.result.Result Unit error.LexError × Lexer compact)) ⦃ r =>
      Moves state (afterLex r) (.ok (⟨Spec.Lexical.start_kind (interpolatedOf c), state.pos.val, e.val⟩,
        .string (interpolatedOf c) :: stack state)) ⦄ := by
  have hlen := bs_len state hs.1
  step with save_context_eq state c hs.2.2.1 hl as ⟨st1, v, l, hst1, hv1, hl1, hv2⟩
  subst hst1
  have hk : interpolated_string.start_kind c.interpolation =
      ok (Spec.Lexical.start_kind (interpolatedOf c)) := by
    unfold interpolated_string.start_kind Spec.Lexical.start_kind interpolatedOf
    cases c.interpolation <;> rfl
  rw [hk]
  step with emit_eq { state with contexts := v, context_levels := l } _ e hroom
    as ⟨st2, hE, g1, g2, g3, g4⟩
  have hlive : live st2 = c :: live state := by
    unfold live
    rw [g3, g4]
    exact hv2
  have hb : (state.brackets.val.take state.depth.val).take (c.depth.val - c.fields.val) =
      state.brackets.val.take state.depth.val := by
    rw [hf, Nat.sub_zero, hc, List.take_of_length_le (by rw [hlen])]
  refine ⟨hE, ?_, ?_⟩
  · rw [stack, hlive, g1, g2]
    rw [build_top _ c _ (by rw [hlen, hc]), hb]
    simp only [fieldsOf, hf, List.nil_append]
    rfl
  · have hsl := hs.2.2.1
    refine ⟨by rw [g1, g2]; exact hs.1, by rw [g1]; exact hs.2.1,
      by rw [g3, g4]; exact hv1, by rw [g4]; scalar_tac, ?_, ?_, ?_⟩
    · rw [g1, g2]
      exact hs.2.2.2.2.1
    · rw [hlive, g1, g2]
      refine ⟨⟨hq, by scalar_tac, by scalar_tac, by simp [hp, hf]⟩, by rw [hlen, hc],
        code_all state hs hcode, ?_, ?_⟩
      · intro b hb'
        rw [hf, Nat.sub_zero, List.drop_eq_nil_of_le (by simp)] at hb'
        cases hb'
      · rw [hb]
        exact hs.2.2.2.2.2.1
    · intro c' hc' _
      rw [hlive] at hc'
      cases hc'
      rw [hc, g1]

theorem start_moves (state : Lexer compact) (c : Context) (e : Usize) (I : Interpolated) (n : Nat)
    (hs : StackInv state) (hcode : text_mode (stack state) = none)
    (hroom : state.tokens.val.length < Usize.max) (hl : state.context_levels.val < 149)
    (hc : c.depth = state.depth) (hf : c.fields.val = 0) (hp : c.part = .Text)
    (hq : c.quote.val = 39 ∨ c.quote.val = 34) (hI : interpolatedOf c = I)
    (hn : e.val = state.pos.val + n) :
    ((do
      let state1 ← save_context state c
      let tk ← interpolated_string.start_kind c.interpolation
      let l ← emit state1 tk e
      ok (core.result.Result.Ok (), l)) : Result (core.result.Result Unit error.LexError × Lexer compact)) ⦃ r =>
      Moves state (afterLex r) (.ok (⟨Spec.Lexical.start_kind I, state.pos.val, state.pos.val + n⟩,
        .string I :: stack state)) ⦄ := by
  have key := start_tail state c e hs hcode hroom hl hc hf hp hq
  rw [hI, hn] at key
  exact key

theorem lex_string_start_stack (source : Slice U8) (state : Lexer compact) (quote_at : Usize)
    (kind : Interpolation) (raw : Bool) (hs : StackInv state)
    (hcode : text_mode (stack state) = none)
    (hroom : state.tokens.val.length < Usize.max) (hsize : source.length + 3 ≤ Usize.max)
    (hqa : quote_at.val = state.pos.val +
      (string_prefix ((specSrc source).drop state.pos.val)).length)
    (hq : (specSrc source).getD quote_at.val 0 = 39 ∨ (specSrc source).getD quote_at.val 0 = 34)
    (hraw : raw = raw_prefix (string_prefix ((specSrc source).drop state.pos.val)))
    (hp : (if templateOf kind then tstringprefix else fstringprefix).accepts
      (string_prefix ((specSrc source).drop state.pos.val)) = true) :
    lex_string_start source state quote_at kind raw ⦃ r => Moves state (afterLex r)
      (fstring_start (stack state) (templateOf kind) (specSrc source) state.pos.val) ⦄ := by
  have hlt : quote_at.val < source.length :=
    seedbed_python.lexer.name.lt_of_getD source quote_at.val
      (by rcases hq with h | h <;> rw [h] <;> exact Nat.zero_lt_succ _)
  have hos : open_strings (stack state) = state.context_levels.val := by
    rw [open_strings_stack]
    exact Nat.min_eq_left hs.2.2.1
  have hsl : quote_at.val < (specSrc source).length := by simp [specSrc]; scalar_tac
  have hdrop : (specSrc source).drop quote_at.val =
      (specSrc source).getD quote_at.val 0 :: (specSrc source).drop (quote_at.val + 1) := by
    rw [List.drop_eq_getElem_cons hsl]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsl]
  have hn : (if templateOf kind then TSTRING_START else FSTRING_START).longest
        ((specSrc source).drop state.pos.val) =
      some ((string_prefix ((specSrc source).drop state.pos.val)).length +
        if (specSrc source).getD (quote_at.val + 1) 0 = (specSrc source).getD quote_at.val 0 ∧
          (specSrc source).getD (quote_at.val + 2) 0 = (specSrc source).getD quote_at.val 0
        then 3 else 1) := by
    have hw : ((specSrc source).drop state.pos.val).drop
        (string_prefix ((specSrc source).drop state.pos.val)).length =
        (specSrc source).getD quote_at.val 0 :: (specSrc source).drop (quote_at.val + 1) := by
      rw [List.drop_drop, ← hqa]
      exact hdrop
    have h := start_longest (templateOf kind) _ _ _ hq hw hp
    rw [Spec.Lexical.drop_getD, Spec.Lexical.drop_getD] at h
    exact h
  have hopen := opening_eq _ hq ((specSrc source).drop (quote_at.val + 1))
  rw [← hdrop, Spec.Lexical.drop_getD, Spec.Lexical.drop_getD] at hopen
  unfold interpolated_string.lex_string_start fstring_start
  simp only [hn, ← hqa, hopen, hos]
  split
  · next h =>
    have h' : MAXFSTRINGLEVEL ≤ state.context_levels.val + 1 := by
      simp [MAX_NESTED_STRINGS] at h
      simp only [MAXFSTRINGLEVEL]
      scalar_tac
    simp only [h', ↓reduceIte, WP.spec_ok]
    rfl
  · next h =>
    have hl : state.context_levels.val < 149 := by
      simp [MAX_NESTED_STRINGS] at h
      scalar_tac
    have h' : ¬ MAXFSTRINGLEVEL ≤ state.context_levels.val + 1 := by
      simp only [MAXFSTRINGLEVEL]
      scalar_tac
    simp only [h', ↓reduceIte]
    step as ⟨quote, hquote⟩
    have hq1 : quote.val = (specSrc source).getD quote_at.val 0 := by
      rw [hquote, seedbed_python.lexer.name.specSrc_getD source quote_at.val hlt,
        getElem!_pos source.val quote_at.val (by scalar_tac)]
    step as ⟨i, hi⟩
    step with seedbed_python.lexer.name.byte_at_getD as ⟨b1, hb1⟩
    have hraw' : raw_prefix (string_prefix ((specSrc source).drop state.pos.val)) = raw := hraw.symm
    split
    · next he1 =>
      step as ⟨i2, hi2⟩
      step with seedbed_python.lexer.name.byte_at_getD as ⟨b2, hb2⟩
      have hb1' : (specSrc source).getD (quote_at.val + 1) 0 = (specSrc source).getD quote_at.val 0 := by
        rw [← hi, ← hb1, ← hq1, he1]
      split
      · next he2 =>
        have hb2' : (specSrc source).getD (quote_at.val + 2) 0 = (specSrc source).getD quote_at.val 0 := by
          rw [← hi2, ← hb2, ← hq1, of_decide_eq_true he2]
        step as ⟨e, he⟩
        refine start_moves state _ e _ _ hs hcode hroom hl rfl rfl rfl (by rw [hq1]; exact hq) ?_
          (by simp only [hb1', hb2', and_self, ↓reduceIte]; scalar_tac)
        simp only [interpolatedOf, hraw', hq1, hb1', hb2', and_self, decide_true, he2]
        cases kind <;> rfl
      · next he2 =>
        have hb2' : ¬ (specSrc source).getD (quote_at.val + 2) 0 = (specSrc source).getD quote_at.val 0 := by
          rw [← hi2, ← hb2, ← hq1]
          intro hh
          exact he2 (decide_eq_true (UScalar.eq_of_val_eq hh))
        simp only [Std.bind_ok]
        refine start_moves state _ i _ _ hs hcode hroom hl rfl rfl rfl (by rw [hq1]; exact hq) ?_
          (by simp only [hb2', and_false, ↓reduceIte]; scalar_tac)
        simp only [interpolatedOf, hraw', hq1, hb1', hb2', and_false, decide_false, he2]
        cases kind <;> rfl
    · next he1 =>
      have hb1' : ¬ (specSrc source).getD (quote_at.val + 1) 0 = (specSrc source).getD quote_at.val 0 := by
        rw [← hi, ← hb1, ← hq1]
        intro hh
        exact he1 (UScalar.eq_of_val_eq hh)
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      refine start_moves state _ i _ _ hs hcode hroom hl rfl rfl rfl (by rw [hq1]; exact hq) ?_
        (by simp only [hb1', false_and, ↓reduceIte]; scalar_tac)
      simp only [interpolatedOf, hraw', hq1, hb1', false_and, decide_false]
      cases kind <;> rfl

end Proofs.Lexical.Stacks
