import Proofs.TypeScript.Parser.DriverFailure
import Spec.TypeScript.Full.OptionalChainRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.member

open Spec.TypeScript

theorem optional_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    optional src s.mode q ⦃ next => Delivers src (q.depth.val + 1) (valuePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .optional_chain ctx q.pos.val)) next s ⦄ := by
  rw [Full.run_incremental_optional_chain _ rfl rfl, Full.chainEntry]
  unfold optional
  apply WP.spec_bind (scanner.scan_correct src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok left =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken left).kind = specTokenKind left.kind by rfl,
      show specTokenKind .QuestionDot = .questionDot by rfl]
    by_cases start : specTokenKind left.kind = .questionDot
    case neg =>
      simp only [ite_eq_right start, ↓reduceIte, failed, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left start, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    let child := {q with pos := left.span.stop}
    apply Delivers.forward_failure (q := child) (ctx := ctx) ih hm hc h
    exact Full.chainPending_run (extra := Full.driverRules) (ctx := ctx) rfl

end seedbed_typescript.parser.driver.member
