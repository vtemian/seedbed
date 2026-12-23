import Proofs.TypeScript.Parser.DriverAssignmentKind
import Proofs.TypeScript.Parser.DriverAssignmentRight
import Proofs.TypeScript.Parser.Parse
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.assignment

open Spec.TypeScript

private theorem call_operator (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (left : full.Parsed) (a : Full.Node) (first : Initial.Derivation)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (rel : full.NodeRel (specSource src) t left a left.span.stop.val)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.prependReply first (Full.assignmentRest ctx a left.span.stop.val
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
          .assignment_operator ctx left.span.stop.val)
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
          .assignment_expression ctx))))
      (.Call (.Node .AssignmentOperator) { q with pos := left.span.stop }
        (.AssignmentOperator ⟨s.log.live, q, left⟩)) t := by
  let child := { q with pos := left.span.stop }
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t child (.Node .AssignmentOperator) ctx rfl hm hc ext.2.1)
  intro r u post
  change dispatch.StagePost (NodeValue (specSource src)) t r u
    (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .assignment_operator ctx left.span.stop.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [resume, after_operator]
      exact pending_spec h grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [resume, after_operator, WP.spec_ok] <;>
        apply Delivers.done <;> refine ⟨grow, ?_⟩
      case Miss =>
        refine ⟨a, left.span.stop.val, first.append {}, by rw [reply.2]; rfl,
          ⟨left, rfl, rel.grow more⟩, ?_⟩
        simp [reply.1, ht, Initial.Derivation.append]
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok value =>
    obtain ⟨op, _, middle, hit, ⟨operator, rfl, rfl, span, means⟩, tokens⟩ := reply
    have hi := rel.2.2.bounds.2
    rw [rel.2.1] at hi
    have valid : left.span.stop.val ≤ (specSource src).length := hi
    have progress := Full.incremental_progress (r := .assignment_operator) rfl valid hit
    rw [Full.assignmentRest_hit hit]
    simp only [resume, after_operator, WP.spec_ok]
    exact call_right src s u q ctx left operator a op first middle
      (hm.trans (congrArg specMode more.1.symm)) hc h h32 ih grow (rel.grow more)
      ⟨rfl, span, means⟩ progress (by rw [tokens, ht])

theorem after_head_spec (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (left : full.Parsed) (a : Full.Node) (tr : Initial.Derivation)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (rel : full.NodeRel (specSource src) t left a left.span.stop.val)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens) :
    (do let next ← after_head t s.log.live q (.Ok (.Node left)); ok (next, t)) ⦃ next u =>
      Delivers src (q.depth.val + 1) (nodePost src s (Full.assignmentFallbackReply ctx q.pos.val
        (.hit a left.span.stop.val tr)
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
          .assignment_operator ctx)
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
          .assignment_expression ctx))) next u ⦄ := by
  obtain ⟨_, eq, rfl⟩ := file.result_of_spec (left_hand_side_spec rel.2.2)
  let first := { tr with marks :=
    ⟨.assignment_expression, "conditional", q.pos.val, left.span.stop.val⟩ :: tr.marks }
  cases allow : a.kind.isLeftHandSide with
  | false =>
    rw [Full.assignmentFallbackReply_skip rfl allow]
    simp only [after_head, eq, allow, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨ext, a, left.span.stop.val, first, rfl, ⟨left, rfl, rel⟩, ht⟩
  | true =>
    rw [Full.assignmentFallbackReply_hit rfl allow]
    simp only [after_head, eq, allow, ↓reduceIte, Std.bind_ok, WP.spec_ok]
    exact call_operator src s t q ctx left a first hm hc h h32 ih ext rel ht

end seedbed_typescript.parser.driver.assignment
