import Proofs.TypeScript.Parser.DriverMissing
import Spec.TypeScript.Full.AssertionEntry
import Spec.TypeScript.Full.IncrementalGrowth
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.unary

open Spec.TypeScript

theorem exhausted_spec {src : Slice U8} {s t : full.Parser} {depth : Nat}
    (h : s.log.Valid) (ext : full.Extends s t) :
    exhausted t s.log.live ⦃ next u => Delivers src depth (nodePost src s
      (.fail .exhausted)) next u ⦄ := by
  unfold exhausted
  apply WP.spec_bind (trace.Trace.rollback h ext.2.1 ext.2.2.2)
  rintro log ⟨valid, _, tokens⟩
  simp only [failed, Std.bind_ok, WP.spec_ok]
  apply Delivers.done
  exact ⟨⟨ext.1, valid, ext.2.2.1, by simp [tokens]⟩, rfl⟩

private theorem publish_assertion (src : Slice U8) (s u : full.Parser) (ctx : Initial.Context)
    (pos : Nat) (depth : Usize) (left right : token.Token) (id : full.NodeId) (ty : Full.Node)
    (p : full.Parsed) (v : Full.Node) (first last : Initial.Derivation)
    (h32 : U32.max < Usize.max) (ext : full.Extends s u)
    (lo : left.span.start.val ≤ p.span.stop.val)
    (hi : p.span.stop.val ≤ (specSource src).length)
    (hty : full.Means (specSource src) u id ty)
    (rel : full.NodeRel (specSource src) u p v p.span.stop.val)
    (tokens : u.log.tokens.map specToken =
      s.log.tokens.map specToken ++ (specToken left :: (first.tokens ++ specToken right :: last.tokens))) :
    asserted_operand src u ⟨s.log.live, left.span.start,
      ⟨right.span.stop, depth, full.project ctx⟩⟩ id (.Ok (.Node p)) ⦃ next out =>
      Delivers src (depth.val + 1) (nodePost src s
        (Full.assertionFinish ctx pos (specToken left) ty first (specToken right)
          (.hit v p.span.stop.val last))) next out ⦄ := by
  let node : full.Node :=
    ⟨⟨left.span.start, p.span.stop⟩, full.project ctx, .TypeAssertionExpression id p.id⟩
  let value := Full.Node.inContext ctx (specSpan node.span) .typeAssertionExpression
    (.child ty (.child v .nil))
  have hd : full.decodeNode (specSource src) (full.decode (specSource src) u.nodes.val)
      node = some value := by
    have bounds : node.span.start.val ≤ node.span.stop.val ∧
        node.span.stop.val ≤ (specSource src).length := ⟨lo, hi⟩
    have hv := rel.2.2
    unfold full.Means at hty hv
    rw [full.decodeNode, ite_eq_left bounds]
    dsimp only [node, value]
    simp only [hty, hv]
    rfl
  have stop : v.span.stop = p.span.stop.val := congrArg Span.stop rel.2.1
  simp only [asserted_operand, Full.assertionFinish, Initial.cutReply, stop]
  apply WP.spec_mono (driver.publish_spec (s := u) ext.2.1 h32 hd rfl)
  rintro ⟨next, out⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨result, rfl, built⟩)⟩
  · exact Delivers.done ⟨ext.trans grow, Or.inl size⟩
  apply Delivers.done
  refine ⟨ext.trans grow, _, _, _, rfl, ⟨result, rfl, built⟩, ?_⟩
  rw [same]
  exact tokens

theorem call_asserted_operand (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (left right : token.Token) (id : full.NodeId) (ty : Full.Node)
    (first : Initial.Derivation) (hm : ctx.mode = specMode t.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) (ext : full.Extends s t)
    (lo : left.span.start.val ≤ right.span.stop.val)
    (hi : right.span.stop.val ≤ (specSource src).length)
    (hty : full.Means (specSource src) t id ty)
    (ht : t.log.tokens.map specToken =
      s.log.tokens.map specToken ++ (specToken left :: (first.tokens ++ [specToken right]))) :
    Delivers src (q.depth.val + 1) (nodePost src s
      (Full.assertionFinish ctx q.pos.val (specToken left) ty first (specToken right)
        (Full.recoverExpression (specSource src) ctx right.span.stop.val
          (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
            .unary_expression ctx right.span.stop.val))))
      (.Call (.Node .UnaryExpression) { q with pos := right.span.stop }
        (.AssertionOperand ⟨s.log.live, left.span.start, { q with pos := right.span.stop }⟩ id)) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t { q with pos := right.span.stop } (.Node .UnaryExpression) ctx rfl hm hc ext.2.1)
  intro r u post
  change dispatch.StagePost (NodeValue (specSource src)) t r u
    (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .unary_expression ctx right.span.stop.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [resume, asserted_operand]
      exact pending_spec h grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [resume, asserted_operand, WP.spec_ok]
      case Exhausted =>
        rw [reply]
        exact exhausted_spec h grow
      case Miss =>
        rw [reply.2, Full.recoverExpression_miss, Full.assertionFinish_missing]
        apply WP.spec_bind (missing_expression_spec src s u ctx right.span.stop
          (by rw [more.1]; exact hm) grow (depth := q.depth.val + 1))
        intro next done
        rw [WP.spec_ok]
        exact done
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨v, _, last, hit, ⟨p, rfl, rfl, span, means⟩, tokens⟩ := reply
    have progress := Full.incremental_progress (r := .unary_expression) rfl hi hit
    rw [hit, hc]
    simp only [resume, Full.recoverExpression, Initial.choiceReply]
    exact publish_assertion src s u ctx q.pos.val q.depth left right id ty p v first last h32 grow
      (lo.trans progress.1.le) progress.2 (hty.grow more.2.2.1) ⟨rfl, span, means⟩
      (by simp [tokens, ht])

end seedbed_typescript.parser.driver.unary
