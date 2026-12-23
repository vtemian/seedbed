import Proofs.TypeScript.Parser.DriverAssignmentKind
import Proofs.TypeScript.Parser.DriverAssignmentRight
import Proofs.TypeScript.Parser.Parse
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.assignment

open Spec.TypeScript

private theorem call_operator (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (left : cursor.Read) (a : Full.Node) (first : Initial.Derivation)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (rel : left.Valid (specSource src) q.pos.val t a left.stop.val)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Initial.prependReply first (Full.assignmentRest ctx a left.stop.val
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
          .assignment_operator ctx left.stop.val)
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
          .assignment_expression ctx))))
      (.Call (.Node .AssignmentOperator) { q with pos := left.stop }
        (.AssignmentOperator ⟨s.log.live, q, left⟩)) t := by
  let child := { q with pos := left.stop }
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t child (.Node .AssignmentOperator) ctx rfl hm hc ext.2.1)
  intro r u post
  change dispatch.StagePost (NodeValue (specSource src)) t r u
    (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .assignment_operator ctx left.stop.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [resume, after_operator]
      exact cursor_pending_spec h grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [resume, after_operator, WP.spec_ok]
      case Miss =>
        apply WP.spec_bind (rel.grow more).done_spec
        rintro k ⟨x, rfl, related⟩
        rw [WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, a, left.stop.val, first.append {}, by rw [reply.2]; rfl, related, ?_⟩
        simp [reply.1, ht, Initial.Derivation.append]
      all_goals apply Delivers.done <;> refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok value =>
    obtain ⟨op, _, middle, hit, ⟨operator, rfl, rfl, span, means⟩, tokens⟩ := reply
    have progress := Full.incremental_progress (r := .assignment_operator) rfl rel.bound hit
    rw [Full.assignmentRest_hit hit]
    simp only [resume, after_operator, WP.spec_ok]
    exact call_right src s u q ctx left operator a op first middle
      (hm.trans (congrArg specMode more.1.symm)) hc h h32 ih grow (rel.grow more)
      ⟨rfl, span, means⟩ progress (by rw [tokens, ht])

theorem after_head_spec (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (left : cursor.Read) (a : Full.Node) (tr : Initial.Derivation)
    (x : dispatch.Value) (unpacked : cursor.unpack x = ok (some left))
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (rel : left.Valid (specSource src) q.pos.val t a left.stop.val)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens) :
    (do let next ← after_head t s.log.live q (.Ok x); ok (next, t)) ⦃ next u =>
      Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s (Full.assignmentFallbackReply ctx q.pos.val
        (.hit a left.stop.val tr)
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
          .assignment_operator ctx)
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
          .assignment_expression ctx))) next u ⦄ := by
  obtain ⟨_, eq, rfl⟩ := file.result_of_spec (left_hand_side_spec rel.node_rel.2.2)
  let first := { tr with marks :=
    ⟨.assignment_expression, "conditional", q.pos.val, left.stop.val⟩ :: tr.marks }
  cases allow : a.kind.isLeftHandSide with
  | false =>
    rw [Full.assignmentFallbackReply_skip rfl allow]
    simp only [after_head, unpacked, eq, allow, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    apply WP.spec_bind rel.done_spec
    rintro k ⟨v, rfl, related⟩
    rw [WP.spec_ok]
    exact Delivers.done ⟨ext, a, left.stop.val, first, rfl, related, ht⟩
  | true =>
    rw [Full.assignmentFallbackReply_hit rfl allow]
    simp only [after_head, unpacked, eq, allow, ↓reduceIte, Std.bind_ok, WP.spec_ok]
    exact call_operator src s t q ctx left a first hm hc h h32 ih ext rel ht

end seedbed_typescript.parser.driver.assignment
