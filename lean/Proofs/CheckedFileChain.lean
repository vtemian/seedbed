import Proofs.CheckBase
import Proofs.CheckMixed
import Proofs.CheckConv
import Proofs.CheckInt
import Proofs.CheckEscape
import Proofs.CheckFuture
import Proofs.CheckFutureMain
import Proofs.CheckComplexMain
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

theorem spec_check_ne (src : List Nat) (toks : List Spec.Tok) (n : Spec.Node) :
    Spec.check src toks n ≠ none ↔
      (Spec.mixedBytes src toks ∨ Spec.conversion src toks ∨ Spec.escape src toks ∨
        Spec.intTooLong src toks ∨ Spec.futureFeature src n ∨ Spec.complexPart src n) := by
  unfold Spec.check
  by_cases h1 : Spec.mixedBytes src toks <;> by_cases h2 : Spec.conversion src toks <;>
    by_cases h3 : Spec.escape src toks <;> by_cases h4 : Spec.intTooLong src toks <;>
    by_cases h5 : Spec.futureFeature src n <;> by_cases h6 : Spec.complexPart src n <;>
    simp [h1, h2, h3, h4, h5, h6]

theorem check_correct (h32 : U32.max < Usize.max) (source : Slice U8)
    (tokens : Slice token.Token) (arena : tree.Tree) (ns : List Spec.Node)
    (hm : Means (treeView arena) arena.root (.module ns)) :
    check.check source tokens arena ⦃ r =>
      CheckResult (Spec.check (specSrc source) (sigToks tokens) (.module ns) ≠ none) r ⦄ := by
  unfold check.check
  step with check_mixed_bytes_correct source tokens as ⟨r1, h1⟩
  have hB := spec_check_ne (specSrc source) (sigToks tokens) (.module ns)
  refine chain_step _ r1 h1 _ (fun r => CheckResult (Spec.check (specSrc source) (sigToks tokens) (.module ns) ≠ none) r) ?_ (fun e he hp => CheckResult.err (hB.2 (by tauto)) e he)
  intro n1
  step with check_conversions_correct source tokens as ⟨r2, h2⟩
  refine chain_step _ r2 h2 _ _ ?_ (fun e he hp => CheckResult.err (hB.2 (by tauto)) e he)
  intro n2
  step with check_escapes_correct source tokens as ⟨r3, h3⟩
  refine chain_step _ r3 h3 _ _ ?_ (fun e he hp => CheckResult.err (hB.2 (by tauto)) e he)
  intro n3
  step with check_int_digits_correct source tokens as ⟨r4, h4⟩
  refine chain_step _ r4 h4 _ _ ?_ (fun e he hp => CheckResult.err (hB.2 (by tauto)) e he)
  intro n4
  step with check_future_imports_correct h32 source arena ns hm as ⟨r5, h5⟩
  refine chain_step _ r5 h5 _ _ ?_ (fun e he hp => CheckResult.err (hB.2 (by tauto)) e he)
  intro n5
  step with check_complex_parts_correct h32 source arena ns hm as ⟨r6, h6⟩
  refine h6.congr ?_
  rw [hB]
  tauto

end seedbed_python.checkpass
