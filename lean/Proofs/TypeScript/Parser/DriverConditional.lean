import Proofs.TypeScript.Parser.DriverConditionalMiddle
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.conditional

open Spec.TypeScript

private theorem after_test_spec (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (test : full.Parsed) (a : Full.Node) (first : Initial.Derivation)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t)
    (testRel : full.NodeRel (specSource src) t test a test.span.stop.val)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    after_test src t s.log.live q (.Ok (.Node test)) ⦃ next u =>
      Delivers src (q.depth.val + 1) (nodePost src s
        (Initial.prependReply first (Full.conditionalRest (specSource src) ctx a test.span.stop.val
          (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
            .assignment_expression (ctx.enter .conditionalTrue))
          (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
            .assignment_expression ctx)))) next u ⦄ := by
  simp only [after_test, Full.conditionalRest]
  apply WP.spec_bind (scanner.scan_correct src test.span.stop .Normal t.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨ext, rfl⟩
  | Ok x =>
    have scan : Initial.scan (specSource src) test.span.stop.val .normal ctx.mode =
        .ok (specToken x) := hs.symm
    simp only [specScan, kind_ne, Std.bind_ok,
      show specTokenKind x.kind = (specToken x).kind by rfl,
      show specTokenKind .Question = .question by rfl]
    by_cases op : (specToken x).kind = .question
    case neg =>
      simp only [ite_eq_right op, ↓reduceIte, WP.spec_ok]
      apply Delivers.done
      refine ⟨ext, a, test.span.stop.val, first.append {}, rfl, ⟨test, rfl, testRel⟩, ?_⟩
      simp [Initial.Derivation.append, ht]
    have advance := Initial.scan_progress scan (by rw [op]; decide)
    simp only [ite_eq_left op, Bool.false_eq_true, ↓reduceIte]
    have decode : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val)
        ⟨x.span, q.context, .QuestionToken⟩ =
        some (Full.Node.inContext ctx (specSpan x.span) .questionToken .nil) := by
      rw [full.decodeNode, ite_eq_left (primary.scanned_bounds (x := x) scan), hc]
      rfl
    step with primary.record_spec (x := x) (marks := []) ext.2.1 h32 decode rfl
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
    | Ok question =>
      obtain ⟨_, _, _, hit, questionRel, recorded⟩ := post
      cases hit
      rw [WP.spec_ok]
      exact call_middle src s u q ctx test question a first x
        (hm.trans (congrArg specMode more.1.symm)) hc h h32 ih grow (testRel.grow more)
        questionRel advance (by simp [recorded, ht])

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    (do let next ← start s q; ok (next, s)) ⦃ next t => Delivers src (q.depth.val + 1)
      (nodePost src s (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .conditional_expression ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_conditional_expression _ rfl]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (ih s q (.Node .LogicalOr) ctx rfl hm hc h)
  intro r t answer
  change dispatch.StagePost (NodeValue (specSource src)) s r t
    (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .logical_or ctx q.pos.val) at answer
  obtain ⟨ext, reply⟩ := answer
  cases r with
  | Err err =>
    simp only [resume, after_test, WP.spec_ok]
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
    obtain ⟨a, _, tr, hit, ⟨test, rfl, rfl, span, means⟩, tokens⟩ := reply
    let first := { tr with marks :=
      ⟨.conditional_expression, "binary", q.pos.val, test.span.stop.val⟩ :: tr.marks }
    rw [resume, Full.conditionalReply_hit hit]
    exact after_test_spec src s t q ctx test a first
      (hm.trans (congrArg specMode ext.1.symm)) hc h h32 ih ext ⟨rfl, span, means⟩ tokens

end seedbed_typescript.parser.driver.conditional
