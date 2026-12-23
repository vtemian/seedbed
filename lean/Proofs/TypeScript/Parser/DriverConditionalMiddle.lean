import Proofs.TypeScript.Parser.DriverConditionalRight
import Proofs.TypeScript.Parser.Parse
import Proofs.TypeScript.Parser.TokenEq
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.conditional

open Spec.TypeScript

private theorem after_true_spec (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (test : cursor.Read) (question : full.Parsed) (yes : cursor.Read) (a b : Full.Node)
    (first middle : Initial.Derivation) (x : token.Token)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t)
    (testRel : test.Valid (specSource src) q.pos.val t a test.stop.val)
    (questionRel : full.Means (specSource src) t question.id
      (Full.Node.inContext ctx (specSpan x.span) .questionToken .nil))
    (yesRel : full.Means (specSource src) t yes.node.id b)
    (value : dispatch.Value) (unpacked : cursor.unpack value = ok (some yes))
    (advance : test.stop.val < yes.stop.val)
    (ht : t.log.tokens.map specToken =
      s.log.tokens.map specToken ++ first.tokens ++ [specToken x] ++ middle.tokens) :
    after_true src t ⟨s.log.live, q, test.node, question⟩ (.Ok value) ⦃ next u =>
      Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
        (Initial.prependReply first (Full.conditionalColon (specSource src) ctx a
          test.stop.val (specToken x) b yes.stop.val middle
          (Initial.run (Full.incremental Full.driverRules) (specSource src)
            q.depth.val .assignment_expression ctx)))) next u ⦄ := by
  simp only [after_true, unpacked, Std.bind_ok, Full.conditionalColon]
  apply WP.spec_bind (scanner.scan_correct src yes.stop .Normal t.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨ext, rfl⟩
  | Ok y =>
    have scan : Initial.scan (specSource src) yes.stop.val .normal ctx.mode =
        .ok (specToken y) := hs.symm
    simp only [specScan, kind_ne, Std.bind_ok,
      show specTokenKind y.kind = (specToken y).kind by rfl,
      show specTokenKind .Colon = .colon by rfl]
    by_cases op : (specToken y).kind = .colon
    case neg =>
      simp only [ite_eq_right op, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨ext, rfl⟩
    have progress := Initial.scan_progress scan (by rw [op]; decide)
    simp only [ite_eq_left op, Bool.false_eq_true, ↓reduceIte]
    have decode : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val)
        ⟨y.span, q.context, .ColonToken⟩ =
        some (Full.Node.inContext ctx (specSpan y.span) .colonToken .nil) := by
      rw [full.decodeNode, ite_eq_left (primary.scanned_bounds (x := y) scan), hc]
      rfl
    step with primary.record_spec (x := y) (marks := []) ext.2.1 h32 decode rfl
      as ⟨r, u, answer⟩
    obtain ⟨more, post⟩ := answer
    have grow := ext.trans more
    cases r with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      refine ⟨grow, ?_⟩
      cases e
      case TooLarge => exact post
      case Miss => cases post.2
      all_goals cases post
    | Ok colon =>
      obtain ⟨_, _, _, hit, colonRel, recorded⟩ := post
      cases hit
      rw [WP.spec_ok]
      exact call_right src s u q ctx test question.id yes.node.id colon a b first middle x y
        (hm.trans (congrArg specMode more.1.symm)) hc h h32 ih grow (testRel.grow more)
        (questionRel.grow more.2.2.1) (yesRel.grow more.2.2.1) colonRel
        ⟨advance.trans progress.1, progress.2⟩ (by simp [recorded, ht])

theorem call_middle (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (test : cursor.Read) (question : full.Parsed) (a : Full.Node)
    (first : Initial.Derivation) (x : token.Token)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t)
    (testRel : test.Valid (specSource src) q.pos.val t a test.stop.val)
    (questionRel : full.NodeRel (specSource src) t question
      (Full.Node.inContext ctx (specSpan x.span) .questionToken .nil) x.span.stop.val)
    (advance : test.stop.val < x.span.stop.val ∧ x.span.stop.val ≤ (specSource src).length)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens ++ [specToken x]) :
    Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Initial.prependReply first (Full.conditionalMiddle (specSource src) ctx a test.stop.val
        (specToken x) (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
          .assignment_expression (ctx.enter .conditionalTrue) x.span.stop.val)
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
          .assignment_expression ctx))))
      (.Call (.Node .AssignmentExpression)
        { q with pos := question.span.stop, context :=
          { q.context with allow_in := true, allow_arrow_return := false, decorator := false } }
        (.ConditionalTrue ⟨s.log.live, q, test.node, question⟩)) t := by
  let child := { q with pos := question.span.stop, context :=
    { q.context with allow_in := true, allow_arrow_return := false, decorator := false } }
  have context : child.context = full.project (ctx.enter .conditionalTrue) := by
    simp only [child, hc]
    rfl
  apply Delivers.call (Nat.lt_succ_self _)
    (ih.cursorNode (q := child) (ctx := ctx.enter .conditionalTrue) .AssignmentExpression rfl hm context ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue (specSource src) question.span.stop.val) t r u
    (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .assignment_expression (ctx.enter .conditionalTrue) question.span.stop.val) at post
  rw [← questionRel.1] at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [resume, after_true]
      exact cursor_pending_spec h grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [resume, after_true, failed, Std.bind_ok, WP.spec_ok] <;>
        apply Delivers.done <;> refine ⟨grow, ?_⟩
      case Miss =>
        rw [reply.2]
        change Initial.Reply.fail (α := Full.Node) (.syntaxError x.span.stop.val) =
          .fail (.syntaxError question.span.stop.val)
        rw [questionRel.1]
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok value =>
    obtain ⟨b, _, middle, hit, rel, tokens⟩ := reply
    have progress := Full.incremental_progress (r := .assignment_expression) rfl advance.2 hit
    obtain ⟨yes, unpacked, valid⟩ := cursor.unpack_spec rel progress.1.le
    rw [hit, valid.end_eq]
    exact after_true_spec src s u q ctx test question yes a b first middle x
      (hm.trans (congrArg specMode more.1.symm)) hc h h32 ih grow (testRel.grow more)
      (questionRel.grow more).2.2 valid.node_rel.2.2 value unpacked
      (by rw [← valid.end_eq]; exact advance.1.trans progress.1) (by simp [tokens, ht])

end seedbed_typescript.parser.driver.conditional
