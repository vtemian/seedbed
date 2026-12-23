import Proofs.TypeScript.Parser.DriverStatementRest
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.statements

open Spec.TypeScript

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    (do let next ← start s q; ok (next, s)) ⦃ next t => Delivers src (q.depth.val + 1)
      (relatedPost (dispatch.ItemsValue (specSource src)) s
        (Initial.run (Full.incremental Full.driverRules) (specSource src)
          (q.depth.val + 1) .statement_list ctx q.pos.val)) next t ⦄ := by
  let head : list.Head := ⟨s.log.live, q.pos, q.depth, q.context,
    ⟨⟨q.pos, q.pos⟩, alloc.vec.Vec.new full.NodeId, false⟩⟩
  simp only [start, trace.Trace.checkpoint, list.begin_eq, request_eq, Std.bind_ok, WP.spec_ok]
  rw [Full.run_incremental_statement_list (extra := Full.driverRules) q.depth.val rfl]
  apply Delivers.tagged
  by_cases le : q.pos.val ≤ (specSource src).length
  · have forget (a : Initial.Reply (Initial.Items Full.Node)) :
        Initial.prependReply {} a = a := by cases a <;> simp [Initial.prependReply, Initial.Derivation.append]
    have valid := list.Head.Valid.initial (specSource src) s s.log.live q.pos q.depth q.context
      q.pos (Nat.le_refl _) le
    simpa only [forget] using
      rest_spec src s s head ctx q.pos.val q.pos.val [] {} q.depth.val
        ((specSource src).length - q.pos.val + 1) h ih hm hc rfl rfl (.refl h) valid
        (by simp) (Nat.lt_succ_self _)
  rw [Full.decoratorRest_succ _ _ _ _ _ (fun hit => (Full.statementItem_progress hit).1)]
  apply Delivers.call (Nat.lt_succ_self _) (ih s q (.Node .StatementListItem) ctx rfl hm hc h)
  intro r t post
  change dispatch.StagePost (NodeValue (specSource src)) s r t
    (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .statement_list_item ctx q.pos.val) at post
  obtain ⟨ext, reply⟩ := post
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [resume, resume_statement, after_item]
      exact decorators.pending_list h ext (by rw [reply.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        exact False.elim (le (Full.incremental_statement_item_bound (ctx := ctx) (d := q.depth.val)
          (by rw [reply.2]; simp) (by intro e; rw [reply.2]; simp)))
      all_goals
        simp only [resume, resume_statement, after_item, WP.spec_ok]
        apply Delivers.done
        refine ⟨ext, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨node, _, tr, hit, ⟨item, rfl, rfl, _, means⟩, tokens⟩ := reply
    have advance := Full.statementItem_progress hit
    exact False.elim (le (advance.1.le.trans advance.2))

end seedbed_typescript.parser.driver.statements
