import Proofs.TypeScript.Parser.DriverDecoratorRest
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.decorators

open Spec.TypeScript

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    (do let next ← start s q; ok (next, s)) ⦃ next t => Delivers src (q.depth.val + 1)
      (relatedPost (dispatch.ItemsValue (specSource src)) s
        (Initial.run (Full.incremental Full.driverRules) (specSource src)
          (q.depth.val + 1) .decorator_list ctx q.pos.val)) next t ⦄ := by
  let head : list.Head := ⟨s.log.live, q.pos, q.depth, q.context,
    ⟨⟨q.pos, q.pos⟩, alloc.vec.Vec.new full.NodeId, false⟩⟩
  simp only [start, trace.Trace.checkpoint, list.begin_eq, request_eq, Std.bind_ok, WP.spec_ok]
  rw [Full.run_incremental_decorator_list (extra := Full.driverRules) q.depth.val rfl]
  apply Delivers.tagged
  rw [Full.decoratorListReply]
  apply Delivers.call (Nat.lt_succ_self _) (ih s q (.Node .Decorator) ctx rfl hm hc h)
  intro r t post
  change dispatch.StagePost (NodeValue (specSource src)) s r t
    (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .decorator ctx q.pos.val) at post
  obtain ⟨ext, reply⟩ := post
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [resume, after_item]
      exact pending_list h ext (by rw [reply.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        simp only [resume, after_item, failed, Std.bind_ok, ↓reduceIte, WP.spec_ok,
          show alloc.vec.Vec.is_empty (alloc.vec.Vec.new full.NodeId) = ok true by rfl]
        exact Delivers.done ⟨ext, reply.1, by rw [reply.2]; rfl⟩
      all_goals
        simp only [resume, after_item, WP.spec_ok]
        apply Delivers.done
        refine ⟨ext, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨node, _, tr, hit, ⟨item, rfl, rfl, _, means⟩, tokens⟩ := reply
    have advance := Full.incremental_decorator_progress hit
    have valid := list.Head.Valid.initial (specSource src) t s.log.live q.pos q.depth q.context
      q.pos (Nat.le_refl _) (advance.1.le.trans advance.2)
    rw [hit]
    simp only [resume, after_item]
    step with list.append_spec src t head item item.span.stop false valid means advance.1 advance.2
      as ⟨after, saved, _, depth, context, _, ready⟩
    simp only [request_eq, Std.bind_ok, WP.spec_ok]
    exact rest_spec src s t after ctx q.pos.val item.span.stop.val [node] tr q.depth.val
      ((specSource src).length - item.span.stop.val + 1) h ih hm (context.trans hc)
      (congrArg UScalar.val depth) saved ext ready (by simp) tokens (Nat.lt_succ_self _)

end seedbed_typescript.parser.driver.decorators
