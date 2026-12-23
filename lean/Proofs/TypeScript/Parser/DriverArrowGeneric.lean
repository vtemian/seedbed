import Proofs.TypeScript.Parser.DriverArrowFollowing
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.arrow_probe

open Spec.TypeScript

theorem generic_at_spec (src : Slice U8) (mode : token.Mode) (pos : Usize)
    (ctx : Initial.Context) (hm : ctx.mode = specMode mode) :
    generic_at src mode (full.project ctx) pos ⦃ r =>
      readDecision r = Full.genericArrowAt (specSource src) ctx pos.val ⦄ := by
  unfold generic_at Full.genericArrowAt
  apply WP.spec_bind (scanner.scan_correct src pos .Normal mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      readDecision, specScan]
  | Ok first =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, specScan,
      show (specToken first).kind = specTokenKind first.kind by rfl,
      show (specToken first).span.stop = first.span.stop.val by rfl]
    cases mode with
    | Ts =>
      have ts : (ctx.mode == .ts) = true := by rw [hm]; rfl
      simp only [ts, ↓reduceIte, kind_eq, name_eq, Std.bind_ok, decide_eq_true_eq,
        show specTokenKind .KwConst = .kwConst by rfl]
      cases Full.arrowName ctx (specTokenKind first.kind) <;>
        by_cases constant : specTokenKind first.kind = .kwConst <;>
        simp [constant, readDecision, Decision.decode]
    | Tsx =>
      have tsx : (ctx.mode == .ts) = false := by rw [hm]; rfl
      simp only [tsx, Bool.false_eq_true, ↓reduceIte, kind_eq, name_eq, Std.bind_ok,
        decide_eq_true_eq, show specTokenKind .KwConst = .kwConst by rfl]
      by_cases constant : specTokenKind first.kind = .kwConst
      case neg =>
        simp only [ite_eq_right constant]
        cases Full.arrowName ctx (specTokenKind first.kind)
        · rw [WP.spec_ok]
          rfl
        · exact tsx_after_spec src .Tsx first.span.stop ctx hm
      simp only [ite_eq_left constant]
      apply WP.spec_bind (scanner.scan_correct src first.span.stop .Normal .Tsx)
      intro word hw
      simp only [specGoal, ← hm] at hw
      rw [← hw]
      cases word with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          readDecision, specScan]
      | Ok t =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, property_eq, Std.bind_ok, specScan,
          show (specToken t).kind = specTokenKind t.kind by rfl,
          show (specToken t).span.stop = t.span.stop.val by rfl]
        cases Initial.NameRole.property.accepts (specTokenKind t.kind)
        · rw [WP.spec_ok]
          rfl
        · exact tsx_after_spec src .Tsx t.span.stop ctx hm

end seedbed_typescript.parser.driver.arrow_probe
