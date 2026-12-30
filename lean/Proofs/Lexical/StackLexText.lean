import Proofs.Lexical.StackQuoted
import Proofs.Lexical.MiddleLoop
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Stacks

variable {compact : Bool}

open Spec.Lexical seedbed_python seedbed_python.lexer seedbed_python.lexer.interpolated_string
  Proofs.Lexical.Middles seedbed_python.parser

theorem emit_moves (state : Lexer compact) (kind : Spec.TokenKind) (e : Usize) (hs : StackInv state)
    (hroom : state.tokens.val.length < Usize.max) :
    emit state kind e ⦃ st =>
      Moves state (.Ok st) (.ok (⟨kind, state.pos.val, e.val⟩, stack state)) ⦄ := by
  apply WP.spec_mono (emit_eq state kind e hroom)
  rintro st ⟨hE, g1, g2, g3, g4⟩
  refine ⟨hE, ?_, ?_⟩
  · simp only [stack, live, g1, g2, g3, g4]
  · simpa only [StackInv, live, g1, g2, g3, g4] using hs

theorem text_mode_top (state : Lexer compact) (hs : StackInv state) (c : Context)
    (ht : (live state).head? = some c) : text_mode (stack state) = middleOf c := by
  obtain ⟨cs, hL⟩ := live_cons state c ht
  obtain ⟨hc, hle, _, _, _, htop⟩ := top_ctx state hs c cs hL
  rw [stack, hL]
  apply text_mode_build _ c cs hc (by rw [bs_len state hs.1]; exact hle)
  intro hp
  rw [bs_len state hs.1, htop hp]

theorem middle_kind_eq (c : Context) :
    interpolated_string.middle_kind c.interpolation =
      ok (Spec.Lexical.middle_kind (interpolatedOf c)) := by
  unfold interpolated_string.middle_kind Spec.Lexical.middle_kind interpolatedOf
  cases c.interpolation <;> rfl

theorem lex_text_stack (source : Slice U8) (state : Lexer compact) (c : Context) (m : Middle)
    (hs : StackInv state) (ht : (live state).head? = some c)
    (hm : text_mode (stack state) = some m)
    (hroom : state.tokens.val.length < Usize.max) (hlt : state.pos.val < source.length)
    (hsize : source.length + 3 ≤ Usize.max) :
    lex_text source state c ⦃ r =>
      Moves state (afterLex r) (interpolated_text (stack state) m (specSrc source) state.pos.val) ⦄ := by
  have hmc : middleOf c = some m := by rw [← text_mode_top state hs c ht]; exact hm
  obtain ⟨cs, hL⟩ := live_cons state c ht
  obtain ⟨hct, _, _, _, _, htop⟩ := top_ctx state hs c cs hL
  obtain ⟨hms, hsp, hdb, _, _⟩ := middle_facts c m hmc
  have hq : QuoteOk m := by
    unfold QuoteOk
    rw [hms]
    exact hct.1
  have hpF : c.part ≠ .Field := by
    intro h
    simp only [middleOf, h, reduceCtorEq] at hmc
  unfold lex_text interpolated_text
  dsimp only
  step with closes_eq source state.pos c m hms hq as ⟨b, hb⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← hb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    step with opens_field_eq source state.pos c m hdb as ⟨b1, hb1⟩
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hb1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      step with closes_spec_eq source state.pos c m hsp as ⟨b2, hb2⟩
      cases b2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← hb2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have he : ends_middle m ((specSrc source).drop state.pos.val) = false := by
          simp only [ends_middle, ← hb, ← hb1, ← hb2, Bool.or_false]
        have hi : state.pos.val ≤ (specSrc source).length := by
          simp only [specSrc, List.length_map]
          scalar_tac
        step with scan_text_eq source state.pos c m hmc hct.1 as ⟨r, hr⟩
        step as ⟨cf, hcf⟩
        cases r with
        | Ok v =>
          cases cf with
          | Continue val =>
            simp only [unbranch, core.result.Result.Ok.injEq] at hcf
            subst hcf
            cases hst : Spec.Lexical.middle_token m (specSrc source) state.pos.val with
            | error e => simp [hst, specEnd, Except.map] at hr
            | ok t =>
              simp only [hst, specEnd, Except.map, Except.ok.injEq] at hr
              obtain ⟨hk, hst0, hlt0, _⟩ := middle_token_ok m _ _ t hi he hst
              have hnle : ¬ v ≤ state.pos := by scalar_tac
              simp only [hnle, ↓reduceIte, middle_kind_eq, Std.bind_ok]
              step with emit_moves state _ v hs hroom as ⟨st, hst'⟩
              simp only [Except.map]
              have htk : t = ⟨Spec.Lexical.middle_kind (interpolatedOf c), state.pos.val, v.val⟩ := by
                cases t
                simp only at hk hst0 hr
                rw [hk, hst0, hr, hms]
              rw [htk]
              exact hst'
          | Break e =>
            cases e with
            | Ok y => exact nomatch y
            | Err e => simp [unbranch] at hcf
        | Err e =>
          cases cf with
          | Continue val => simp [unbranch] at hcf
          | Break e' =>
            cases e' with
            | Ok y => exact nomatch y
            | Err e' =>
              simp only [unbranch, core.result.Result.Err.injEq] at hcf
              subst hcf
              simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from]
              cases hst : Spec.Lexical.middle_token m (specSrc source) state.pos.val with
              | error e2 =>
                simp only [hst, specEnd, Except.map, Except.error.injEq] at hr
                simp only [Std.bind_tc_ok, Std.bind_ok, WP.spec_ok, Except.map]
                exact hr
              | ok t => simp [hst, specEnd, Except.map] at hr
      · simp only [↓reduceIte]
        rw [← hb2]
        simp only [↓reduceIte]
        have hpT : c.part ≠ .Text := by
          intro h
          simp only [middleOf, h, Option.some.injEq] at hmc
          subst hmc
          simp [closes_field] at hb2
        exact close_field_eq state c hs ht hpT (htop hpF) hroom (by scalar_tac)
    · simp only [↓reduceIte]
      rw [← hb1]
      simp only [↓reduceIte]
      exact open_field_eq state c hs ht hpF hroom (by scalar_tac)
  · simp only [↓reduceIte]
    rw [← hb]
    simp only [↓reduceIte]
    exact lex_string_end_eq state c m hs ht hmc hroom (by scalar_tac)

end Proofs.Lexical.Stacks
