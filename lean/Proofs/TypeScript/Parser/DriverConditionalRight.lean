import Proofs.TypeScript.Parser.DriverPending
import Spec.TypeScript.Full.ConditionalRun
import Spec.TypeScript.Full.IncrementalGrowth
import Proofs.TypeScript.Parser.DriverCursorCarry
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.conditional

open Spec.TypeScript

private theorem push_conditional_spec {src : Source} {s : full.Parser} (ctx : Initial.Context)
    {test no : full.Parsed} {question yes colon : full.NodeId} {a b c : Full.Node}
    {x y : Span} (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (testRel : full.NodeRel src s test a test.span.stop.val)
    (questionRel : full.Means src s question (Full.Node.inContext ctx x .questionToken .nil))
    (yesRel : full.Means src s yes b)
    (colonRel : full.Means src s colon (Full.Node.inContext ctx y .colonToken .nil))
    (noRel : full.NodeRel src s no c no.span.stop.val) (lo : test.span.start.val ≤ no.span.stop.val) :
    full.Parser.push s ⟨⟨test.span.start, no.span.stop⟩, full.project ctx,
      .ConditionalExpression test.id question yes colon no.id⟩ ⦃ result out =>
      full.Extends s out ∧ out.log = s.log ∧
        ((result = .Err .TooLarge ∧ U32.max < out.nodes.val.length) ∨
          ∃ item, result = .Ok item ∧
            full.NodeRel src out item (Full.Node.conditional ctx a x b y c) no.span.stop.val) ⦄ := by
  obtain ⟨_, ls, lm⟩ := testRel
  obtain ⟨_, rs, rm⟩ := noRel
  have hi := rm.bounds.2
  rw [rs] at hi
  have bounds : test.span.start.val ≤ no.span.stop.val ∧ no.span.stop.val ≤ src.length := ⟨lo, hi⟩
  refine driver.push_spec h h32 ?_ ?_
  · unfold full.Means at lm questionRel yesRel colonRel rm
    rw [full.decodeNode, ite_eq_left bounds]
    simp only [full.resolveConditional, lm, questionRel, yesRel, colonRel, rm,
      Full.Node.conditional, ls, rs]
    rfl
  · rw [Full.Node.conditional, ls, rs]
    rfl

theorem call_right (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (test : cursor.Read) (question yes : full.NodeId) (colon : full.Parsed)
    (a b : Full.Node) (first middle : Initial.Derivation) (x y : token.Token)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t)
    (testRel : test.Valid (specSource src) q.pos.val t a test.stop.val)
    (questionRel : full.Means (specSource src) t question
      (Full.Node.inContext ctx (specSpan x.span) .questionToken .nil))
    (yesRel : full.Means (specSource src) t yes b)
    (colonRel : full.NodeRel (specSource src) t colon
      (Full.Node.inContext ctx (specSpan y.span) .colonToken .nil) y.span.stop.val)
    (advance : test.stop.val < y.span.stop.val ∧ y.span.stop.val ≤ (specSource src).length)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens ++
      [specToken x] ++ middle.tokens ++ [specToken y]) :
    Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Initial.prependReply first (Full.conditionalRight ctx a test.stop.val
        (specToken x) b middle (specToken y)
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
          .assignment_expression ctx y.span.stop.val))))
      (.Call (.Node .AssignmentExpression) { q with pos := colon.span.stop }
        (.ConditionalFalse ⟨s.log.live, q.context, test.node, question, yes, colon⟩)) t := by
  let child := { q with pos := colon.span.stop }
  apply Delivers.call (Nat.lt_succ_self _)
    (ih.cursorNode (q := child) .AssignmentExpression rfl hm hc ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue (specSource src) colon.span.stop.val) t r u
    (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .assignment_expression ctx colon.span.stop.val) at post
  rw [← colonRel.1] at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [resume, after_false]
      exact cursor_pending_spec h grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [resume, after_false, failed, Std.bind_ok, WP.spec_ok] <;>
        apply Delivers.done <;> refine ⟨grow, ?_⟩
      case Miss =>
        rw [reply.2]
        change Initial.Reply.fail (α := Full.Node) (.syntaxError y.span.stop.val) =
          .fail (.syntaxError colon.span.stop.val)
        rw [colonRel.1]
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok value =>
    obtain ⟨c, _, tr, hit, rel, tokens⟩ := reply
    have progress := Full.incremental_progress (r := .assignment_expression) rfl advance.2 hit
    obtain ⟨no, unpacked, noRel⟩ := cursor.unpack_spec rel progress.1.le
    have lo := (testRel.start_le.trans advance.1.le).trans noRel.lo
    have root := (testRel.lo.trans testRel.gap).trans advance.1.le
    rw [hit, noRel.end_eq]
    simp only [resume, after_false, unpacked, Std.bind_ok, hc, cursor.publish, publish, Std.bind_assoc,
      Full.conditionalRight, Initial.cutReply, Initial.prependReply]
    apply WP.spec_bind (push_conditional_spec ctx grow.2.1 h32 (testRel.node_rel.grow more)
      (questionRel.grow more.2.2.1) (yesRel.grow more.2.2.1) (colonRel.grow more).2.2
      noRel.node_rel lo)
    rintro ⟨added, out⟩ ⟨bigger, same, built⟩
    rcases built with ⟨rfl, size⟩ | ⟨node, rfl, valid⟩
    · simp only [failed, Std.bind_ok]
      erw [Std.bind_ok]
      change (do let next ← cursor.carry (.Done (.Err (.Parse .TooLarge))) no.stop; ok (next, out)) ⦃ _ ⦄
      simp only [cursor.carry, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨grow.trans bigger, Or.inl size⟩
    erw [Std.bind_ok]
    apply WP.spec_bind (noRel.normalized.replace root valid).done_spec
    rintro k ⟨item, rfl, related⟩
    rw [WP.spec_ok]
    apply Delivers.done
    refine ⟨grow.trans bigger, _, _, _, rfl, related, ?_⟩
    simp [same, tokens, ht, Initial.Derivation.append]

end seedbed_typescript.parser.driver.conditional
