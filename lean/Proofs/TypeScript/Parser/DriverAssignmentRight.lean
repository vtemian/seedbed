import Proofs.TypeScript.Parser.DriverBinaryPublish
import Proofs.TypeScript.Parser.DriverPending
import Proofs.TypeScript.Parser.DriverCursorCarry
import Spec.TypeScript.Full.AssignmentRun
import Spec.TypeScript.Full.IncrementalGrowth
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.assignment

open Spec.TypeScript

theorem call_right (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (left : cursor.Read) (operator : full.Parsed) (a op : Full.Node)
    (first middle : Initial.Derivation)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (rel : left.Valid (specSource src) q.pos.val t a left.stop.val)
    (opRel : full.NodeRel (specSource src) t operator op operator.span.stop.val)
    (advance : left.stop.val < operator.span.stop.val ∧
      operator.span.stop.val ≤ (specSource src).length)
    (ht : t.log.tokens.map specToken =
      s.log.tokens.map specToken ++ first.tokens ++ middle.tokens) :
    Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Initial.prependReply first (Full.assignmentRight ctx a left.stop.val op
        operator.span.stop.val middle
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
          .assignment_expression ctx operator.span.stop.val))))
      (.Call (.Node .AssignmentExpression) { q with pos := operator.span.stop }
        (.PowerRight ⟨s.log.live, q.context, left.node, operator⟩)) t := by
  let child := { q with pos := operator.span.stop }
  apply Delivers.call (Nat.lt_succ_self _)
    (ih.cursorNode (q := child) .AssignmentExpression rfl hm hc ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue (specSource src) operator.span.stop.val) t r u
    (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .assignment_expression ctx operator.span.stop.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [resume, power.right]
      exact cursor_pending_spec h grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [resume, power.right, failed, Std.bind_ok, WP.spec_ok] <;>
        apply Delivers.done <;> refine ⟨grow, ?_⟩
      case Miss => rw [reply.2]; rfl
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok value =>
    obtain ⟨b, _, tr, hit, itemRel, tokens⟩ := reply
    have progress := Full.incremental_progress (r := .assignment_expression) rfl advance.2 hit
    obtain ⟨p, unpacked, rhs⟩ := cursor.unpack_spec itemRel progress.1.le
    have lower := (rel.lo.trans rel.gap).trans advance.1.le
    have nodeLo := (rel.start_le.trans advance.1.le).trans rhs.lo
    rw [hit, rhs.end_eq, Full.assignmentRight_hit]
    simp only [resume, power.right, unpacked, Std.bind_ok, hc, cursor.publish, publish, Std.bind_assoc,
      Initial.prependReply]
    apply WP.spec_bind (binary.push_binary_spec ctx grow.2.1 h32 (rel.node_rel.grow more) (opRel.grow more)
      rhs.node_rel nodeLo)
    rintro ⟨added, out⟩ ⟨bigger, same, built⟩
    rcases built with ⟨rfl, size⟩ | ⟨node, rfl, valid⟩
    · simp only [failed, Std.bind_ok]
      erw [Std.bind_ok]
      change (do let next ← cursor.carry (.Done (.Err (.Parse .TooLarge))) p.stop; ok (next, out)) ⦃ _ ⦄
      simp only [cursor.carry, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨grow.trans bigger, Or.inl size⟩
    erw [Std.bind_ok]
    apply WP.spec_bind (rhs.normalized.replace lower valid).done_spec
    rintro k ⟨x, rfl, related⟩
    rw [WP.spec_ok]
    apply Delivers.done
    refine ⟨grow.trans bigger, _, _, _, rfl, related, ?_⟩
    simp [same, tokens, ht, Initial.Derivation.append]

end seedbed_typescript.parser.driver.assignment
