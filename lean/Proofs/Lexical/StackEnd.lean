import Proofs.Lexical.StackText
import Proofs.Encoding
import Proofs.Indentation
import Proofs.TokenCapacity
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Stacks

variable {compact : Bool}

open Spec.Lexical seedbed_python seedbed_python.lexer seedbed_python.lexer.interpolated_string
  Proofs.Lexical.Middles

theorem end_tail (state : Lexer compact) (c : Context) (cs : List Context) (hs : StackInv state)
    (hL : live state = c :: cs) (hp : c.part = .Text) (w : Usize)
    (hw : w.val = (f_quote (interpolatedOf c)).length)
    (hroom : state.tokens.val.length < Usize.max) (hpos : state.pos.val + 3 ≤ Usize.max) :
    ((do
      let e ← state.pos + w
      let tk ← interpolated_string.end_kind c.interpolation
      let state1 ← emit state tk e
      let l ← drop_context state1
      ok (core.result.Result.Ok (), l)) : Result (core.result.Result Unit error.LexError × Lexer compact)) ⦃ r =>
      Moves state (afterLex r) (.ok (⟨Spec.Lexical.end_kind (interpolatedOf c), state.pos.val,
        state.pos.val + (f_quote (interpolatedOf c)).length⟩, (stack state).drop 1)) ⦄ := by
  obtain ⟨hct, hle, hcsF, hbr, hch, htop⟩ := top_ctx state hs c cs hL
  have hdc : c.depth = state.depth := htop (by rw [hp]; simp)
  have hf0 : c.fields.val = 0 := hct.2.2.2.1 hp
  have hlen := bs_len state hs.1
  have hl0 := levels_pos state c cs hL
  have hw3 : w.val ≤ 3 := by
    rw [hw]
    cases hT : c.triple <;> simp [f_quote, Quote.text, interpolatedOf, hT]
  have hk : interpolated_string.end_kind c.interpolation =
      ok (Spec.Lexical.end_kind (interpolatedOf c)) := by
    unfold interpolated_string.end_kind Spec.Lexical.end_kind interpolatedOf
    cases c.interpolation <;> rfl
  have hdrop : (stack state).drop 1 = build (state.brackets.val.take state.depth.val) cs := by
    rw [stack, hL, build_top _ c cs (by rw [hlen, hdc])]
    simp only [fieldsOf, hf0, List.nil_append, List.drop_one, List.tail_cons, Nat.sub_zero]
    rw [List.take_of_length_le (by rw [hlen, hdc])]
  step as ⟨e, he⟩
  rw [hk]
  step with emit_eq state _ e hroom as ⟨st1, hE, g1, g2, g3, g4⟩
  step with drop_context_eq st1 (by rw [g4]; exact hl0) (by rw [g3, g4]; exact hs.2.2.1)
    as ⟨st2, l, hst2, hl2, hl3⟩
  subst hst2
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hE
  have hlive : @live compact { st1 with context_levels := l } = cs := by
    unfold live
    dsimp only
    have hl1 : live st1 = live state := by
      unfold live
      rw [g3, g4]
    rw [hl3, hl1, hL]
    rfl
  refine ⟨⟨a1, ?_, a3, a4, a5, a6, a7, a8⟩, ?_, ?_⟩
  · dsimp only at a2 ⊢
    rw [← a2, he, hw]
  · rw [hdrop, stack, hlive]
    dsimp only
    rw [g1, g2]
  · have hchain : Chain (state.brackets.val.take state.depth.val) (c :: cs) := by
      have := hs.2.2.2.2.2.1
      rw [hL] at this
      exact this
    rw [g4] at hl2
    have hsl := hs.2.2.1
    have hs149 := hs.2.2.2.1
    refine ⟨by dsimp only; rw [g1, g2]; exact hs.1, by dsimp only; rw [g1]; exact hs.2.1,
      by dsimp only; rw [g3]; scalar_tac, by dsimp only; scalar_tac, ?_, ?_, ?_⟩
    · dsimp only
      rw [g1, g2]
      exact hs.2.2.2.2.1
    · rw [hlive]
      dsimp only
      rw [g1, g2]
      have h5 := hchain.2.2.2.2
      rw [hdc, hf0, Nat.sub_zero, List.take_of_length_le (by rw [hlen])] at h5
      exact h5
    · intro c' hc' hp'
      rw [hlive] at hc'
      exact absurd (hcsF c' (List.mem_of_mem_head? hc')) hp'

theorem lex_string_end_eq (state : Lexer compact) (c : Context) (m : Middle) (hs : StackInv state)
    (ht : (live state).head? = some c) (hm : middleOf c = some m)
    (hroom : state.tokens.val.length < Usize.max) (hpos : state.pos.val + 3 ≤ Usize.max) :
    lex_string_end state c ⦃ r => Moves state (afterLex r)
      (if m.in_field then .error (.UnexpectedByte state.pos.val)
       else .ok (⟨Spec.Lexical.end_kind m.string, state.pos.val,
         state.pos.val + (f_quote m.string).length⟩, (stack state).drop 1)) ⦄ := by
  obtain ⟨cs, hL⟩ := live_cons state c ht
  unfold interpolated_string.lex_string_end
  unfold middleOf at hm
  cases hp : c.part with
  | Field =>
    rw [hp] at hm
    cases hm
  | Spec =>
    rw [hp] at hm
    cases hm
    simp only [WP.spec_ok, ↓reduceIte]
    rfl
  | ResumedSpec =>
    rw [hp] at hm
    cases hm
    simp only [WP.spec_ok, ↓reduceIte]
    rfl
  | Text =>
    rw [hp] at hm
    cases hm
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hT : c.triple
    · simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
      exact end_tail state c cs hs hL hp 1#usize
        (by simp [f_quote, Quote.text, interpolatedOf, hT]) hroom hpos
    · simp only [↓reduceIte, Std.bind_ok]
      exact end_tail state c cs hs hL hp 3#usize
        (by simp [f_quote, Quote.text, interpolatedOf, hT]) hroom hpos

theorem stack_inv_empty (st : Lexer compact) (h0 : st.depth.val = 0) (hl : st.context_levels.val = 0) :
    StackInv st ∧ stack st = [] := by
  have hlive : live st = [] := by simp [live, hl]
  refine ⟨⟨by rw [h0]; simp, by rw [h0]; simp, by rw [hl]; simp, by rw [hl]; simp, ?_, ?_, ?_⟩, ?_⟩
  · rw [h0]
    intro b hb
    simp at hb
  · rw [hlive]
    trivial
  · rw [hlive]
    intro c hc
    cases hc
  · rw [stack, hlive, h0]
    simp [build, bracketsOf]

theorem start_state_stack (compact : Bool) (source : Slice U8) :
    start_state compact source ⦃ r => ∀ st, r = .Ok st → StackInv st ∧ stack st = [] ⦄ := by
  unfold start_state empty_state
  simp only [Std.bind_assoc, Std.bind_ok]
  step
  step with token_capacity_spec
  simp only [packed.empty_eq, Std.bind_ok]
  step with encoding.has_byte_order_mark_spec as ⟨b, hb⟩
  have hw : encoding.BYTE_ORDER_MARK_WIDTH.val = 3 := by simp [encoding.BYTE_ORDER_MARK_WIDTH]
  split
  · next hbt =>
    step with encoding.check_declaration_spec source encoding.BYTE_ORDER_MARK_WIDTH true
      (by rw [hw]; exact hb hbt) as ⟨r⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Continue x =>
      simp only []
      unfold push
      step with packed.push_value packed.emptyTokens _ compact packed.empty_room as ⟨v, hv⟩
      intro st hst
      simp only [core.result.Result.Ok.injEq] at hst
      subst hst
      exact stack_inv_empty _ rfl rfl
    | Break e =>
      cases e with
      | Ok x => exact nomatch x
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, Std.bind_tc_ok, WP.spec_ok]
        intro st hst
        cases hst
  · step with encoding.check_declaration_spec source 0#usize false (by scalar_tac) as ⟨r⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Continue x =>
      simp only [WP.spec_ok]
      intro st hst
      simp only [core.result.Result.Ok.injEq] at hst
      subst hst
      exact stack_inv_empty _ rfl rfl
    | Break e =>
      cases e with
      | Ok x => exact nomatch x
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, Std.bind_tc_ok, WP.spec_ok]
        intro st hst
        cases hst

end Proofs.Lexical.Stacks
