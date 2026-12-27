import Proofs.CheckBase
import Proofs.CheckMixed
import Proofs.CheckConv
import Proofs.CheckInt
import Proofs.CheckEscape
import Proofs.CheckFuture
import Proofs.CheckFutureMain
import Proofs.CheckComplexMain
import Proofs.CheckStream
import Proofs.CheckFields
import Proofs.AsciiSource
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

theorem chain_step {T : Type} (p : Prop) (r1 : core.result.Result Unit error.ParseError)
    (hr : CheckResult p r1) (k : Result (core.result.Result T error.ParseError))
    (R : core.result.Result T error.ParseError → Prop)
    (hk : ¬ p → k ⦃ r => R r ⦄)
    (hb : ∀ e, (∃ o, e = error.ParseError.InvalidSyntax o) → p → R (.Err e)) :
    (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ => k
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          T (core.convert.FromSame error.ParseError) residual) ⦃ r => R r ⦄ := by
  cases r1 with
  | Ok u =>
    cases u
    step with core.result.Result.Insts.CoreOpsTry.branch_Ok.spec as ⟨cf, hcf⟩
    subst hcf
    exact hk (fun hp => (hr.1.1 rfl) hp)
  | Err e =>
    step with core.result.Result.Insts.CoreOpsTry.branch_Err.spec as ⟨cf, hcf⟩
    subst hcf
    step with from_residual_spec as ⟨r, hr'⟩
    subst hr'
    have hp : p := by
      by_contra hn
      exact absurd (hr.1.2 hn) (by simp)
    exact hb e (hr.2 e rfl) hp

theorem CheckResult.or_left {p q : Prop} {r : core.result.Result Unit error.ParseError}
    (hp : ¬ p) (h : CheckResult q r) : CheckResult (p ∨ q) r := by
  refine ⟨?_, h.2⟩
  rw [h.1]
  simp [hp]

theorem CheckResult.err_or {p : Prop} (hp : p) (e : error.ParseError)
    (he : ∃ o, e = error.ParseError.InvalidSyntax o) : CheckResult p (.Err e) :=
  CheckResult.err hp e he

theorem check_branch_ne (p : Prop) [Decidable p] (e : Spec.CheckError) (r : Option Spec.CheckError) :
    (if p then some e else r) ≠ none ↔ p ∨ r ≠ none := by
  by_cases h : p <;> simp [h]

theorem spec_check_ne (src : List Nat) (toks : List Spec.Tok) (n : Spec.Node) :
    Spec.check src toks n ≠ none ↔
      (Spec.mixedBytes src toks ∨ Spec.conversion src toks ∨ Spec.escape src toks ∨
        Spec.intTooLong src toks ∨ Spec.invalidField src toks ∨ Spec.futureFeature src n ∨
        Spec.complexPart src n) := by
  simp only [Spec.check, check_branch_ne, ne_self_iff_false, or_false]

def LiteralBad (src : List Nat) (toks : List Spec.Tok) : Prop :=
  Spec.mixedBytes src toks ∨ Spec.conversion src toks ∨ Spec.escape src toks ∨ Spec.intTooLong src toks

theorem check_literals_correct (source : Slice U8) (tokens : Slice token.Token) :
    check.check_literals source tokens ⦃ r => CheckResult (LiteralBad (specSrc source) (sigToks tokens)) r ⦄ := by
  unfold check.check_literals LiteralBad
  step with check_mixed_bytes_correct source tokens as ⟨r1, h1⟩
  refine chain_step _ r1 h1 _ _ ?_ (fun e h hp => CheckResult.err (by tauto) e h)
  intro n1
  step with check_conversions_correct source tokens as ⟨r2, h2⟩
  refine chain_step _ r2 h2 _ _ ?_ (fun e h hp => CheckResult.err (by tauto) e h)
  intro n2
  step with check_escapes_correct source tokens as ⟨r3, h3⟩
  refine chain_step _ r3 h3 _ _ ?_ (fun e h hp => CheckResult.err (by tauto) e h)
  intro n3
  step with check_int_digits_correct source tokens as ⟨r4, h4⟩
  exact h4.congr (by tauto)

theorem check_stream_correct (source : Slice U8) (tokens : Slice token.Token) :
    check.check_stream source tokens ⦃ r => r = .Ok () →
      ¬ LiteralBad (specSrc source) (sigToks tokens) ∧
      ((∀ i j, Spec.constantName (specSrc source) i j = false) →
        ¬ Spec.invalidField (specSrc source) (sigToks tokens)) ⦄ := by
  obtain ⟨r1, hm, h1⟩ := stream_inputs (check_mixed_bytes_correct source tokens)
  obtain ⟨r2, hc, h2⟩ := stream_inputs (check_conversions_correct source tokens)
  obtain ⟨r3, he, h3⟩ := stream_inputs (check_escapes_correct source tokens)
  obtain ⟨r4, hd, h4⟩ := stream_inputs (check_int_digits_correct source tokens)
  unfold check.check_stream LiteralBad
  refine WP.spec_mono (check_stream_loop_eq source tokens r1 r2 r3 r4 _ _ _ _ hm hc he hd) ?_
  intro r hr ok
  obtain ⟨p, q, u, v, clear⟩ := hr ok
  refine ⟨not_or.mpr ⟨h1.1.mp p,
    not_or.mpr ⟨h2.1.mp q, not_or.mpr ⟨h3.1.mp u, h4.1.mp v⟩⟩⟩, ?_⟩
  intro ascii
  have clean := clear ascii ⟨[], 0, false⟩ [] rfl rfl ⟨by simp, by simp⟩ (by simp)
  change Spec.Check.fieldsBad _ _ (sigDrop tokens 0) = false at clean
  rw [sigDrop_zero] at clean
  simp [Spec.invalidField, clean]

def TokenBad (src : List Nat) (toks : List Spec.Tok) : Prop :=
  LiteralBad src toks ∨ Spec.invalidField src toks

theorem check_tokens_correct (source : Slice U8) (tokens : Slice token.Token) :
    check.check_tokens source tokens ⦃ r => CheckResult (TokenBad (specSrc source) (sigToks tokens)) r ⦄ := by
  unfold check.check_tokens TokenBad
  step with check_stream_correct source tokens as ⟨stream, hs⟩
  cases stream
  · obtain ⟨good, clear⟩ := hs rfl
    step with ascii_source_eq source as ⟨ascii, ha⟩
    split
    next h =>
      rw [WP.spec_ok]
      exact CheckResult.ok (not_or.mpr ⟨good, clear (ha h)⟩)
    step with check_fields_correct source tokens as ⟨r, h⟩
    exact CheckResult.or_left good h
  step with check_literals_correct source tokens as ⟨r, hr⟩
  refine chain_step _ r hr _ _ ?_ (fun e he h => CheckResult.err (.inl h) e he)
  intro ok
  step with check_fields_correct source tokens as ⟨r, h⟩
  exact CheckResult.or_left ok h

theorem check_parsed_correct (h32 : U32.max < Usize.max) (source : Slice U8)
    (tokens : Slice token.Token) (arena : tree.Tree) (scan : Bool) (ns : List Spec.Node)
    (hm : Means (treeView arena) arena.root (.module ns)) (hsafe : NoPatternsIfFalse arena scan) :
    check.check_parsed source tokens arena scan ⦃ r =>
      CheckResult (Spec.check (specSrc source) (sigToks tokens) (.module ns) ≠ none) r ⦄ := by
  unfold check.check_parsed
  step with check_tokens_correct source tokens as ⟨r1, h1⟩
  unfold TokenBad LiteralBad at h1
  have hB := spec_check_ne (specSrc source) (sigToks tokens) (.module ns)
  refine chain_step _ r1 h1 _ (fun r => CheckResult (Spec.check (specSrc source) (sigToks tokens) (.module ns) ≠ none) r) ?_ (fun e he hp => CheckResult.err (hB.2 (by tauto)) e he)
  intro n1
  step with check_future_imports_correct h32 source arena ns hm as ⟨r5, h5⟩
  refine chain_step _ r5 h5 _ _ ?_ (fun e he hp => CheckResult.err (hB.2 (by tauto)) e he)
  intro n5
  cases scan
  · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    have n6 := no_complex_part source arena ns hm
      (fun _ nd _ hi => hsafe rfl nd (List.mem_of_getElem? hi))
    apply CheckResult.ok
    rw [hB]
    tauto
  · simp only [↓reduceIte]
    step with check_complex_parts_correct h32 source arena ns hm as ⟨r6, h6⟩
    refine h6.congr ?_
    rw [hB]
    tauto

theorem check_correct (h32 : U32.max < Usize.max) (source : Slice U8)
    (tokens : Slice token.Token) (arena : tree.Tree) (ns : List Spec.Node)
    (hm : Means (treeView arena) arena.root (.module ns)) :
    check.check source tokens arena ⦃ r =>
      CheckResult (Spec.check (specSrc source) (sigToks tokens) (.module ns) ≠ none) r ⦄ :=
  check_parsed_correct h32 source tokens arena true ns hm (by simp [NoPatternsIfFalse])

end seedbed_python.checkpass
