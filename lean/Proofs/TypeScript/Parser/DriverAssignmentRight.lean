import Proofs.TypeScript.Parser.DriverBinaryPublish
import Proofs.TypeScript.Parser.DriverPending
import Spec.TypeScript.Full.AssignmentRun
import Spec.TypeScript.Full.IncrementalGrowth
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.assignment

open Spec.TypeScript

theorem call_right (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (left operator : full.Parsed) (a op : Full.Node)
    (first middle : Initial.Derivation)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (rel : full.NodeRel (specSource src) t left a left.span.stop.val)
    (opRel : full.NodeRel (specSource src) t operator op operator.span.stop.val)
    (advance : left.span.stop.val < operator.span.stop.val ∧
      operator.span.stop.val ≤ (specSource src).length)
    (ht : t.log.tokens.map specToken =
      s.log.tokens.map specToken ++ first.tokens ++ middle.tokens) :
    Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.prependReply first (Full.assignmentRight ctx a left.span.stop.val op
        operator.span.stop.val middle
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
          .assignment_expression ctx operator.span.stop.val))))
      (.Call (.Node .AssignmentExpression) { q with pos := operator.span.stop }
        (.PowerRight ⟨s.log.live, q.context, left, operator⟩)) t := by
  let child := { q with pos := operator.span.stop }
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t child (.Node .AssignmentExpression) ctx rfl hm hc ext.2.1)
  intro r u post
  change dispatch.StagePost (NodeValue (specSource src)) t r u
    (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .assignment_expression ctx operator.span.stop.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [resume, power.right]
      exact pending_spec h grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [resume, power.right, failed, Std.bind_ok, WP.spec_ok] <;>
        apply Delivers.done <;> refine ⟨grow, ?_⟩
      case Miss => rw [reply.2]; rfl
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok value =>
    obtain ⟨b, _, tr, hit, ⟨p, rfl, rfl, span, means⟩, tokens⟩ := reply
    have progress := Full.incremental_progress (r := .assignment_expression) rfl advance.2 hit
    have lo := rel.2.2.bounds.1
    rw [rel.2.1] at lo
    have rhs : full.NodeRel (specSource src) u p b p.span.stop.val := ⟨rfl, span, means⟩
    rw [hit, Full.assignmentRight_hit]
    simp only [resume, power.right, hc, publish, Initial.prependReply]
    step with binary.push_binary_spec ctx grow.2.1 h32 (rel.grow more) (opRel.grow more)
      rhs (lo.trans (advance.1.trans progress.1).le) as ⟨added, out, bigger, same, built⟩
    rcases built with ⟨rfl, size⟩ | ⟨node, rfl, valid⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨grow.trans bigger, Or.inl size⟩
    rw [WP.spec_ok]
    apply Delivers.done
    refine ⟨grow.trans bigger, _, _, _, rfl, ⟨node, rfl, valid⟩, ?_⟩
    simp [same, tokens, ht, Initial.Derivation.append]

end seedbed_typescript.parser.driver.assignment
