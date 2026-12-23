import Proofs.TypeScript.Parser.DriverChoice
import Proofs.TypeScript.Parser.DriverPublish
import Spec.TypeScript.Full.SpreadRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.array

open Spec.TypeScript

private theorem publish_spread (src : Slice U8) (s t : full.Parser) (ctx : Initial.Context)
    (pos depth : Nat) (dots : token.Token) (p : full.Parsed) (v : Full.Node)
    (tr : Initial.Derivation) (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (lo : dots.span.start.val ≤ p.span.stop.val)
    (hi : p.span.stop.val ≤ (specSource src).length)
    (span : v.span = specSpan p.span) (means : full.Means (specSource src) t p.id v)
    (tokens : t.log.tokens.map specToken =
      s.log.tokens.map specToken ++ (specToken dots :: tr.tokens)) :
    after_spread t ⟨s.log.live, dots.span, full.project ctx⟩ (.Ok (.Node p)) ⦃ next out =>
      Delivers src depth (nodePost src s
        (Full.spreadFinish ctx pos (specToken dots) (.hit v p.span.stop.val tr))) next out ⦄ := by
  let node : full.Node :=
    ⟨⟨dots.span.start, p.span.stop⟩, full.project ctx, .SpreadElement p.id⟩
  let value := Full.Node.inContext ctx (specSpan node.span) .spreadElement (.child v .nil)
  have hd : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val)
      node = some value := by
    have bounds : node.span.start.val ≤ node.span.stop.val ∧
        node.span.stop.val ≤ (specSource src).length := ⟨lo, hi⟩
    unfold full.Means at means
    rw [full.decodeNode, ite_eq_left bounds]
    simp only [node, means]
    rfl
  simp only [after_spread, Full.spreadFinish, Initial.cutReply, span]
  apply WP.spec_mono (driver.publish_spec (s := t) ext.2.1 h32 hd rfl)
  rintro ⟨next, out⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨item, rfl, rel⟩)⟩
  · apply Delivers.done
    exact ⟨ext.trans grow, Or.inl size⟩
  · apply Delivers.done
    refine ⟨ext.trans grow, _, _, _, rfl, ⟨item, rfl, rel⟩, ?_⟩
    rw [same]
    exact tokens

private theorem call_operand (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (dots : token.Token) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) (ext : full.Extends s t)
    (ht : t.log.tokens = s.log.tokens ++ [dots])
    (hs : Initial.scan (specSource src) q.pos.val .normal ctx.mode = .ok (specToken dots)) :
    Delivers src (q.depth.val + 1) (nodePost src s
      (Full.spreadFinish ctx q.pos.val (specToken dots)
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
          .assignment_expression (ctx.enter .freshAssignment) dots.span.stop.val)))
      (.Call (.Node .AssignmentExpression) { q with pos := dots.span.stop }
        (.SpreadOperand ⟨s.log.live, dots.span, q.context⟩)) t := by
  have mode := hm.trans (congrArg specMode ext.1.symm)
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t { q with pos := dots.span.stop } (.Node .AssignmentExpression)
      (ctx.enter .freshAssignment) rfl mode hc ext.2.1)
  intro r u post
  change dispatch.StagePost (NodeValue (specSource src)) t r u
    (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .assignment_expression (ctx.enter .freshAssignment) dots.span.stop.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [resume, after_spread]
      apply WP.spec_bind (trace.Trace.rollback h grow.2.1 grow.2.2.2)
      rintro log ⟨valid, _, tokens⟩
      rw [WP.spec_ok]
      apply Delivers.done
      exact ⟨⟨grow.1, valid, grow.2.2.1, by simp [tokens]⟩, tokens, by rw [reply.2]; rfl⟩
    | Parse e =>
      cases e <;> simp only [resume, after_spread, failed, Std.bind_ok, WP.spec_ok] <;>
        apply Delivers.done <;> refine ⟨grow, ?_⟩
      case Miss => rw [reply.2]; rfl
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨v, stop, tr, hit, ⟨p, rfl, rel⟩, tokens⟩ := reply
    have bounds := primary.scanned_bounds (x := dots) hs
    have progress := Full.incremental_progress (r := .assignment_expression) rfl bounds.2 hit
    have lo := bounds.1.trans progress.1.le
    rw [hit, rel.1, hc]
    exact publish_spread src s u ctx q.pos.val (q.depth.val + 1) dots p v tr h32 grow
      (rel.1 ▸ lo) (rel.1 ▸ progress.2) rel.2.1 rel.2.2 (by simp [tokens, ht])

theorem spread_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    spread src s q ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .spread_element ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_spread_element _ rfl, Full.spreadElementReply]
  unfold spread
  apply WP.spec_bind (scanner.scan_correct src q.pos .Normal s.mode)
  intro item hi
  simp only [specGoal, ← hm] at hi
  rw [← hi]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨.refl h, rfl⟩
  | Ok dots =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken dots).kind = specTokenKind dots.kind by rfl,
      show specTokenKind .Ellipsis = .ellipsis by rfl,
      show (specToken dots).span.stop = dots.span.stop.val by rfl]
    by_cases hk : specTokenKind dots.kind = .ellipsis
    case neg =>
      simp only [ite_eq_right hk, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte, trace.Trace.checkpoint, Std.bind_ok]
    step with trace.Trace.trace_push_spec s.log dots h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    simp only [WP.spec_ok]
    exact call_operand src s { s with log } q ctx dots hm hc h h32 ih
      (full.Extends.append_log hv ht) ht hi.symm

end seedbed_typescript.parser.driver.array
