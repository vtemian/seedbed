import Proofs.TypeScript.Parser.DriverAssignmentHead
import Proofs.TypeScript.Parser.DriverChoice
import Spec.TypeScript.Full.AssignmentRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver

open Spec.TypeScript

private theorem assignment_fallback (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    Delivers src (q.depth.val + 1) (nodePost src s (Full.assignmentFallbackReply ctx q.pos.val
      (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
        .conditional_expression ctx q.pos.val)
      (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val .assignment_operator ctx)
      (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val .assignment_expression ctx)))
      (.Call (.Node .ConditionalExpression) q (.AssignmentHead s.log.live q)) s := by
  apply Delivers.call (Nat.lt_succ_self _)
    (ih s q (.Node .ConditionalExpression) ctx rfl hm hc h)
  intro r t answer
  change dispatch.StagePost (NodeValue (specSource src)) s r t
    (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .conditional_expression ctx q.pos.val) at answer
  obtain ⟨ext, reply⟩ := answer
  cases r with
  | Err err =>
    simp only [resume, assignment.after_head, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases err with
    | Pending d => exact ⟨reply.1, by rw [reply.2]; rfl⟩
    | Parse e =>
      cases e
      case Miss => exact ⟨reply.1, by rw [reply.2]; rfl⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok value =>
    obtain ⟨a, _, tr, hit, ⟨left, rfl, rfl, span, means⟩, tokens⟩ := reply
    rw [resume, hit]
    exact assignment.after_head_spec src s t q ctx left a tr
      (hm.trans (congrArg specMode ext.1.symm)) hc h h32 ih ext ⟨rfl, span, means⟩ tokens

private theorem assignment_choice {src : Slice U8} {s : full.Parser} {q : full.Request}
    {k : rule.Rule} {frame : Frame} {label : String} {a b : Initial.Reply Full.Node}
    (which : frame = .AfterYield q ∨ frame = .AfterArrow q)
    (start : enter src s q k ⦃ next t => Delivers src q.depth.val (nodePost src s a) next t ⦄)
    (rest : ∀ t : full.Parser, full.Extends s t →
      resume src t frame (.Err (.Parse .Miss)) ⦃ next u =>
        Delivers src (q.depth.val + 1) (nodePost src t b) next u ⦄) :
    Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.choiceReply (Initial.markReply .assignment_expression label q.pos.val a) b))
      (.Call k q frame) s := by
  apply Delivers.call (Nat.lt_succ_self _) start
  intro r t post
  by_cases miss : r = .Err (.Parse .Miss)
  · subst r
    obtain ⟨ext, tokens, rfl⟩ := post
    apply WP.spec_mono (rest t ext)
    rintro ⟨next, u⟩ tail
    exact tail.mono fun _ _ result => dispatch.StagePost.retry ext tokens result
  have keep : resume src t frame r = ok (.Done r, t) := by
    rcases which with rfl | rfl <;> cases r with
    | Ok => simp [resume, after_yield, after_arrow]
    | Err err =>
      cases err with
      | Pending => simp [resume, after_yield, after_arrow]
      | Parse e =>
        cases e <;> first | exact False.elim (miss rfl) | simp [resume, after_yield, after_arrow]
  rw [keep, WP.spec_ok]
  exact Delivers.done ((dispatch.StagePost.tagged post .assignment_expression label q.pos.val).keep miss b)

theorem assignment_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    Delivers src (q.depth.val + 1)
      (nodePost src s (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .assignment_expression ctx q.pos.val))
      (.Call (.Node .YieldExpression) q (.AfterYield q)) s := by
  rw [Full.run_incremental_assignment_expression _ rfl, Full.assignmentReply]
  apply assignment_choice (Or.inl rfl) (ih s q (.Node .YieldExpression) ctx rfl hm hc h)
  intro t ext
  simp only [resume, after_yield, Std.bind_ok, WP.spec_ok]
  have mode : ctx.mode = specMode t.mode := hm.trans (congrArg specMode ext.1.symm)
  apply assignment_choice (Or.inr rfl) (ih t q (.Node .ArrowFunction) ctx rfl mode hc ext.2.1)
  intro u more
  simp only [resume, after_arrow, assignment.fallback, trace.Trace.checkpoint, Std.bind_ok, WP.spec_ok]
  exact assignment_fallback src u q ctx (mode.trans (congrArg specMode more.1.symm))
    hc more.2.1 h32 ih

end seedbed_typescript.parser.driver
