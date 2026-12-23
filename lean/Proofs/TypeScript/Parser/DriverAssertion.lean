import Proofs.TypeScript.Parser.DriverFailure
import Spec.TypeScript.Full.AssertionEntry
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.unary

open Spec.TypeScript

private theorem type_failure (src : Source) (ctx : Initial.Context) (d pos : Nat) :
    Initial.run (Full.incremental Full.driverRules) src d .type ctx pos =
      .fail (if d = 0 then .exhausted else .pending .type) := by
  rw [Initial.run, Full.incremental_pending rfl rfl]
  cases d <;> rfl

theorem assertion_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    assertion src s.mode q ⦃ next => Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .type_assertion ctx q.pos.val)) next s ⦄ := by
  rw [Full.run_incremental_type_assertion _ rfl rfl, Full.assertionEntry]
  cases m : s.mode with
  | Tsx =>
    have mode : ctx.mode = .tsx := hm.trans (congrArg specMode m)
    simp only [assertion, ite_eq_left mode, Std.bind_ok, ↓reduceIte, failed, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  | Ts =>
    have mode : ctx.mode = specMode .Ts := hm.trans (congrArg specMode m)
    have ts : ctx.mode ≠ .tsx := by rw [mode]; decide
    simp only [assertion, ite_eq_right ts, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (scanner.scan_correct src q.pos .Normal .Ts)
    intro item hs
    simp only [specGoal, ← mode] at hs
    rw [← hs]
    cases item with
    | Err e =>
      simp only [failed, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl⟩
    | Ok left =>
      simp only [specScan, kind_ne, Std.bind_ok,
        show (specToken left).kind = specTokenKind left.kind by rfl,
        show specTokenKind .Less = .less by rfl]
      by_cases angle : specTokenKind left.kind = .less
      case neg =>
        simp only [ite_eq_right angle, ↓reduceIte, failed, WP.spec_ok]
        exact Delivers.done ⟨.refl h, rfl, rfl⟩
      simp only [ite_eq_left angle, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      let child := {q with pos := left.span.stop}
      apply Delivers.forward_failure (q := child) (ctx := ctx) ih hm hc h
      exact type_failure (specSource src) ctx q.depth.val left.span.stop.val

end seedbed_typescript.parser.driver.unary
