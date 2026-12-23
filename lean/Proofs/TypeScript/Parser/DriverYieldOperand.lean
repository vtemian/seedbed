import Proofs.TypeScript.Parser.DriverYieldFinish
import Spec.TypeScript.Full.IncrementalGrowth
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.yield_expression

open Spec.TypeScript

private theorem assignment_progress {src : Source} {depth pos stop : Nat} {ctx : Initial.Context}
    {v : Full.Node} {tr : Initial.Derivation} (le : pos ≤ src.length)
    (hit : Initial.run (Full.incremental Full.driverRules) src depth .assignment_expression ctx pos =
      .hit v stop tr) : pos ≤ stop := by
  have done : ∀ r, Initial.run (Full.incremental Full.driverRules) src depth
      .assignment_expression ctx pos ≠ .fail (.pending r) := by
    intro r
    rw [hit]
    intro eq
    cases eq
  rw [Full.incremental_full done] at hit
  exact (Initial.Ranks.run_progress Full.grammar_checked (r := .assignment_expression) rfl le hit).1.le

theorem call_operand (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (keyword : token.Token) (star : Option token.Token)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (ht : t.log.tokens = s.log.tokens ++ (keyword :: star.toList))
    (hk : Initial.scan (specSource src) q.pos.val .normal ctx.mode = .ok (specToken keyword))
    (hs : ∀ x, star = some x → Initial.scan (specSource src) keyword.span.stop.val
      .normal ctx.mode = .ok (specToken x)) :
    let cursor := (star.getD keyword).span.stop
    let op := (star.map (fun x => Operand.Delegate x.span)).getD (.Direct keyword.span.stop)
    Delivers src (q.depth.val + 1) (fun r u =>
      dispatch.StagePost (NodeValue (specSource src)) s r u
        (Full.yieldFinish ctx q.pos.val (specToken keyword) (star.map specToken)
          (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
            .assignment_expression (ctx.enter .freshAssignment) cursor.val)))
      (.Call (.Node .AssignmentExpression) { q with pos := cursor }
        (.YieldOperand ⟨s.log.live, keyword.span.start, q.context, op⟩)) t := by
  intro cursor op
  let child := { q with pos := cursor }
  have mode : (ctx.enter .freshAssignment).mode = specMode t.mode :=
    (Initial.Context.enter_mode _ _).trans (hm.trans (congrArg specMode ext.1.symm))
  have frame : (⟨s.log.live, keyword.span.start, q.context, op⟩ : Head) =
      savedHead s ctx keyword star := by
    rw [hc]
    cases star <;> rfl
  have range : keyword.span.start.val ≤ cursor.val ∧ cursor.val ≤ (specSource src).length := by
    have first := primary.scanned_bounds (x := keyword) hk
    cases star with
    | none => exact first
    | some x =>
      have after := (Initial.scan_valid (hs x rfl)).1.1.bounds
      exact ⟨first.1.trans after.1, after.2⟩
  rw [frame]
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t child (.Node .AssignmentExpression) (ctx.enter .freshAssignment) rfl mode hc ext.2.1)
  intro r u post
  unfold resume
  refine finish_spec (ctx := ctx) (pos := q.pos.val) (depth := q.depth.val + 1)
    (keyword := keyword) (star := star) h h32 ext ht ?_ ?_ post
  · intro x eq
    exact primary.scanned_bounds (x := x) (hs x eq)
  · intro v stop tr hit
    exact range.1.trans (assignment_progress range.2 hit)

end seedbed_typescript.parser.driver.yield_expression
