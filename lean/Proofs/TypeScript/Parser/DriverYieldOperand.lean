import Proofs.TypeScript.Parser.DriverYieldFinish
import Spec.TypeScript.Full.IncrementalGrowth
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.yield_expression

open Spec.TypeScript

theorem call_operand (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (keyword : token.Token) (star : Option token.Token)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (ht : t.log.entries = s.log.entries ++ (keyword :: star.toList).map trace.blank)
    (hk : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal = .ok (specToken keyword))
    (hs : ∀ x, star = some x → Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes keyword.span.stop.val .normal = .ok (specToken x)) :
    let cursor := (star.getD keyword).span.stop
    let op := (star.map (fun x => Operand.Delegate x.span)).getD (.Direct keyword.span.stop)
    Delivers src (q.depth.val + 1) (fun r u =>
      dispatch.StagePost (dispatch.CursorValue src.spec q.pos.val) s r u
        (Full.yieldFinish ctx q.pos.val (specToken keyword) (star.map specToken)
          (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
            .assignment_expression (ctx.enter .freshAssignment) cursor.val)))
      (.Call (.Node .AssignmentExpression) (q.freshAt cursor)
        (.YieldOperand ⟨s.log.live, keyword.span.start, q.context, op⟩)) t := by
  intro cursor op
  let child := q.freshAt cursor
  have mode : (ctx.enter .freshAssignment).mode = specMode t.mode :=
    (Initial.Context.enter_mode _ _).trans (hm.trans (congrArg specMode ext.1.symm))
  have frame : (⟨s.log.live, keyword.span.start, q.context, op⟩ : Head) =
      savedHead s ctx keyword star := by
    rw [hc]
    cases star <;> rfl
  have range : keyword.span.start.val ≤ cursor.val ∧ cursor.val ≤ src.spec.bytes.length := by
    have first := reader.scanned_bounds (x := keyword) hk
    cases star with
    | none => exact first
    | some x =>
      have after := (reader.scan_valid (hs x rfl)).1.1.bounds
      exact ⟨first.1.trans after.1, after.2⟩
  rw [frame]
  apply Delivers.call (Nat.lt_succ_self _)
    (ih.cursorNode (q := child) .AssignmentExpression rfl mode
      (q.freshAt_project cursor hc) ext.2.1)
  intro r u post
  unfold resume
  refine finish_spec (ctx := ctx) (pos := q.pos.val) (depth := q.depth.val + 1)
    (keyword := keyword) (star := star) (start := cursor.val) h h32 ext ht ?_ range.1 ?_ ?_ post
  · intro x eq
    exact reader.scanned_bounds (x := x) (hs x eq)
  · have first := (reader.scan_valid hk).1.1.bounds.1
    cases star with
    | none => exact first
    | some x => exact first.trans (reader.scan_valid (hs x rfl)).1.1.bounds.1
  · intro v stop tr hit
    exact (Full.Read.incremental_progress (r := .assignment_expression) rfl range.2 hit).1.le

end seedbed_typescript.parser.driver.yield_expression
