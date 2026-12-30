import Proofs.Lexical.StackStart
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Stacks

variable {compact : Bool}

open Spec.Lexical seedbed_python seedbed_python.lexer seedbed_python.lexer.interpolated_string
  Proofs.Lexical.Middles seedbed_python.parser Proofs.Lexical.Strings

theorem strings_tok (s : List Nat) (i : Nat) (t : Spec.Tok) (h : strings s i = .ok t) :
    t = ⟨.String, i, t.stop⟩ := by
  unfold strings at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      rfl

theorem quoted_some (st : Stack) (s : List Nat) (i : Nat) (t r : Bool)
    (h : some (t, r) = if fstringprefix.accepts (string_prefix (s.drop i)) then
        some (false, raw_prefix (string_prefix (s.drop i)))
      else if tstringprefix.accepts (string_prefix (s.drop i)) then
        some (true, raw_prefix (string_prefix (s.drop i)))
      else none) :
    quoted st s i = fstring_start st t s i := by
  obtain ⟨h1, -, h3⟩ := dispatch_some _ t r h
  unfold quoted
  cases t
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1
    simp only [h1, ↓reduceIte]
  · simp only [↓reduceIte] at h1
    simp only [h3 rfl, h1, Bool.false_eq_true, ↓reduceIte]

theorem quoted_none (st : Stack) (s : List Nat) (i : Nat)
    (h : none = if fstringprefix.accepts (string_prefix (s.drop i)) then
        some (false, raw_prefix (string_prefix (s.drop i)))
      else if tstringprefix.accepts (string_prefix (s.drop i)) then
        some (true, raw_prefix (string_prefix (s.drop i)))
      else none) :
    quoted st s i = (strings s i).map (·, st) := by
  unfold quoted
  cases hf : fstringprefix.accepts (string_prefix (s.drop i)) <;>
    cases ht : tstringprefix.accepts (string_prefix (s.drop i)) <;>
    simp only [hf, ht, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h ⊢

theorem lex_quoted_stack (source : Slice U8) (state : Lexer compact) (quote_at : Usize) (pfx : U8)
    (hs : StackInv state) (hcode : text_mode (stack state) = none)
    (hroom : state.tokens.val.length < Usize.max) (hsize : source.length + 3 ≤ Usize.max)
    (hpre : string.scan_prefix source state.pos = ok (quote_at, pfx))
    (hq : (specSrc source).getD quote_at.val 0 = 39 ∨ (specSrc source).getD quote_at.val 0 = 34) :
    lex_quoted source state quote_at pfx ⦃ r =>
      Moves state (afterLex r) (quoted (stack state) (specSrc source) state.pos.val) ⦄ := by
  have hsp := string.scan_prefix_eq source state.pos
  rw [hpre, WP.spec_ok] at hsp
  obtain ⟨hqa, hpf⟩ := hsp
  unfold lex_quoted
  step with string.interpolation_prefix_eq pfx ((specSrc source).drop state.pos.val) hpf
    as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [Option.map_none] at ho
    rw [quoted_none _ _ _ ho]
    step with string.lex_string_eq source state.pos quote_at pfx hpre hq as ⟨r, hr⟩
    step as ⟨cf, hcf⟩
    cases r with
    | Ok v =>
      cases cf with
      | Continue val =>
        simp only [unbranch, core.result.Result.Ok.injEq] at hcf
        subst hcf
        cases hst : strings (specSrc source) state.pos.val with
        | error e => simp [hst, specEnd, Except.map] at hr
        | ok t =>
          simp only [hst, specEnd, Except.map, Except.ok.injEq] at hr
          step with emit_eq state _ v hroom as ⟨st, hE, g1, g2, g3, g4⟩
          have ht := strings_tok _ _ t hst
          rw [← hr] at ht
          simp only [Except.map]
          refine ⟨by rw [ht]; exact hE, ?_, ?_⟩
          · simp only [stack, live, g1, g2, g3, g4]
          · simpa only [StackInv, live, g1, g2, g3, g4] using hs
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
          cases hst : strings (specSrc source) state.pos.val with
          | error e2 =>
            simp only [hst, specEnd, Except.map, Except.error.injEq] at hr
            simp only [Std.bind_tc_ok, Std.bind_ok, WP.spec_ok]
            exact hr
          | ok t => simp [hst, specEnd, Except.map] at hr
  | some kr =>
    obtain ⟨kind, raw⟩ := kr
    simp only [Option.map_some] at ho
    obtain ⟨hp, hraw, -⟩ := dispatch_some _ _ _ ho
    rw [quoted_some _ _ _ _ _ ho]
    exact lex_string_start_stack source state quote_at kind raw hs hcode hroom hsize hqa hq hraw hp

end Proofs.Lexical.Stacks
