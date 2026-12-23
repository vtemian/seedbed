import Proofs.TypeScript.Parser.DriverAngleRead
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.angle

open Spec.TypeScript

private theorem holes_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (site : Site)
    (pos : Usize) (ctx : Initial.Context) (fuel : Nat) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (ih : Children src q.depth.val)
    (probe : ctx.flags.typeProbe = true) (enough : (specSource src).length - pos.val < fuel) :
    holes_loop s.mode src q site pos ⦃ k => Delivers src (q.depth.val + 1)
      (anglePost src s site (Full.angleFailure (specSource src) ctx q.depth.val pos.val fuel)) k s ⦄ := by
  induction fuel generalizing pos with
  | zero => exact False.elim (Nat.not_lt_zero _ enough)
  | succ fuel recur =>
    rw [holes_loop, Full.angleFailure, Full.angleRead, ite_eq_left probe]
    apply WP.spec_bind (scanner.scan_correct src pos .Normal s.mode)
    intro item hs
    simp only [specGoal, ← hm] at hs
    rw [← hs]
    cases item with
    | Err e => exact error_spec src s site _ e h
    | Ok t =>
      simp only [specScan, kind_ne, Std.bind_ok,
        show (specToken t).kind = specTokenKind t.kind by rfl,
        show specTokenKind .Comma = .comma by rfl]
      by_cases hk : specTokenKind t.kind = .comma
      case neg =>
        simp only [ite_eq_right hk, ↓reduceIte]
        exact first_spec src s q site pos ctx hm hc h ih
      simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte]
      have hit : Full.angleRead (specSource src) ctx q.depth.val pos.val = .ok (specToken t) := by
        rw [Full.angleRead, ite_eq_left probe, show Initial.scan (specSource src) pos.val
          .normal ctx.mode = .ok (specToken t) from hs.symm]
        simp only [show (specToken t).kind = specTokenKind t.kind by rfl, ite_eq_left hk]
      exact recur t.span.stop (Full.angleRead_remaining hit enough)

def Site.raw (site : Site) (src : Source) (d : Nat) (ctx : Initial.Context) (pos : Nat) :
    Initial.Reply Full.Delimited :=
  match site with
  | .«Type» => Initial.run (Full.incremental Full.driverRules) src d .type_arguments ctx pos
  | .Expression =>
    Initial.run (Full.incremental Full.driverRules) src d .type_arguments_in_expression ctx pos

private theorem raw_eq (site : Site) (src : Source) (d : Nat) (ctx : Initial.Context) (pos : Nat) :
    site.raw src (d + 1) ctx pos = .fail (site.result (Full.angleEntry src ctx d pos)) := by
  cases site with
  | «Type» =>
    exact Full.run_incremental_type_arguments (extra := Full.driverRules) (ctx := ctx) d rfl rfl
  | Expression =>
    exact Full.run_incremental_type_arguments_in_expression (extra := Full.driverRules)
      (ctx := ctx) d rfl rfl

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (site : Site)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    start src s.mode q site ⦃ k => Delivers src (q.depth.val + 1)
      (relatedPost (dispatch.DelimitedValue (specSource src)) s
        (site.raw (specSource src) (q.depth.val + 1) ctx q.pos.val)) k s ⦄ := by
  rw [raw_eq, Full.angleEntry]
  unfold start
  apply WP.spec_bind (scanner.scan_correct src q.pos .TypeDelimiter s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e => exact error_spec src s site _ e h
  | Ok left =>
    have probe : q.context.type_probe = ctx.flags.typeProbe := by rw [hc]; rfl
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken left).kind = specTokenKind left.kind by rfl,
      show specTokenKind .Less = .less by rfl]
    by_cases hl : specTokenKind left.kind = .less
    case neg =>
      simp only [ite_eq_right hl, ↓reduceIte, failed, WP.spec_ok]
      apply Delivers.done
      cases site <;> exact ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left hl, Bool.false_eq_true, ↓reduceIte, probe,
      show (specToken left).span.stop = left.span.stop.val by rfl]
    by_cases hp : ctx.flags.typeProbe = true
    · simp only [ite_eq_left hp]
      exact holes_spec src s q site left.span.stop ctx _ hm hc h ih hp (Nat.lt_succ_self _)
    · simp only [ite_eq_right hp, Full.angleFailure, Full.angleRead]
      exact first_spec src s q site left.span.stop ctx hm hc h ih

end seedbed_typescript.parser.driver.angle
