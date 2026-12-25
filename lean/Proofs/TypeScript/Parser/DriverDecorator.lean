import Proofs.TypeScript.Parser.DriverMissing
import Proofs.TypeScript.Parser.TokenEq
import Spec.TypeScript.Full.DecoratorRun
import Spec.TypeScript.Full.IncrementalGrowth
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.decorator

open Spec.TypeScript

theorem expression_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    expression q ⦃ next => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .decorator_expression ctx q.pos.val)) next s ⦄ := by
  rw [Full.run_incremental_decorator_expression _ rfl, expression, WP.spec_ok]
  let flags := { q.context with decorator := true, permit_const_modifier := false, stop_at_static_block := false }
  let child := { q with context := flags }
  have project : child.context = full.project (ctx.enter .decorator) := by
    simp only [child, flags, hc]
    rfl
  exact Delivers.forward (ih s child (.Node .LeftHandSide) (ctx.enter .decorator) rfl hm project h)

private theorem publish_decorator (src : reader.Input) [src.Fresh] (s u : full.Parser) (ctx : Initial.Context)
    (pos depth : Nat) (item : token.Token) (p : full.Parsed) (v : Full.Node)
    (tr : Initial.Derivation) (h32 : U32.max < Usize.max) (ext : full.Extends s u)
    (lo : item.span.start.val ≤ p.span.stop.val)
    (hi : p.span.stop.val ≤ src.spec.bytes.length)
    (means : full.Means src.spec u p.id v)
    (tokens : trace.view u.log.entries =
      trace.view s.log.entries ++ (Full.HintReport.atom (specToken item) ++ tr.observed)) :
    finish src u ⟨s.log.live, item.span, full.project ctx⟩ (.Ok (.Node p)) ⦃ next out =>
      Delivers src depth (nodePost src s
        (Full.decoratorFinish ctx pos (specToken item) (.hit v p.span.stop.val tr))) next out ⦄ := by
  let node : full.Node :=
    ⟨⟨item.span.start, p.span.stop⟩, full.project ctx, .Decorator p.id⟩
  let value := Full.Node.inContext ctx (specSpan node.span) .decorator (.child v .nil)
  have hd : full.decodeNode src.spec (full.decode src.spec u.nodes.val)
      node = some value := by
    have bounds : node.span.start.val ≤ node.span.stop.val ∧
        node.span.stop.val ≤ src.spec.bytes.length := ⟨lo, hi⟩
    unfold full.Means at means
    rw [full.decodeNode, ite_eq_left bounds]
    dsimp only [node, value]
    simp only [means]
    rfl
  simp only [finish, Full.decoratorFinish, Initial.cutReply]
  apply WP.spec_mono (driver.publish_spec (s := u) ext.2.1 h32 hd rfl)
  rintro ⟨next, out⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨result, rfl, rel⟩)⟩
  · exact Delivers.done ⟨ext.trans grow, Or.inl size⟩
  apply Delivers.done
  refine ⟨ext.trans grow, _, _, _, rfl, ⟨result, rfl, rel⟩, ?_⟩
  rw [same]
  exact tokens

private theorem call_operand (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (item : token.Token) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) (ext : full.Extends s t)
    (ht : t.log.entries = s.log.entries ++ [trace.blank item])
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal = .ok (specToken item)) :
    Delivers src (q.depth.val + 1) (nodePost src s
      (Full.decoratorFinish ctx q.pos.val (specToken item)
        (Full.recoverExpression src.spec ctx item.span.stop.val
          (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
            .decorator_expression ctx item.span.stop.val))))
      (.Call (.Node .DecoratorExpression) { q with pos := item.span.stop }
        (.Decorator ⟨s.log.live, item.span, q.context⟩)) t := by
  have mode := hm.trans (congrArg specMode ext.1.symm)
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t { q with pos := item.span.stop } (.Node .DecoratorExpression) ctx rfl mode hc ext.2.1)
  intro r u post
  change dispatch.StagePost (NodeValue src.spec) t r u
    (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
      .decorator_expression ctx item.span.stop.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [resume, finish]
      exact pending_spec h grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [resume, finish, WP.spec_ok]
      case Miss =>
        rw [reply.2, Full.recoverExpression_miss, Full.decoratorFinish_missing]
        apply WP.spec_bind (missing_expression_spec src s u ctx item.span.stop
          (by rw [more.1]; exact mode) grow (depth := q.depth.val + 1))
        intro next done
        rw [WP.spec_ok]
        exact done
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, ⟨p, rfl, rfl, _, means⟩, tokens⟩ := reply
    have bounds := reader.scanned_bounds (x := item) hs
    have progress := Full.Read.incremental_progress (r := .decorator_expression) rfl bounds.2 hit
    rw [hit, hc]
    simp only [resume, Full.recoverExpression, Initial.choiceReply]
    exact publish_decorator src s u ctx q.pos.val (q.depth.val + 1) item p v tr h32 grow
      (bounds.1.trans progress.1.le) progress.2 means (by simp [tokens, ht])

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next u => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .decorator ctx q.pos.val)) next u ⦄ := by
  rw [Full.run_incremental_decorator _ rfl, Full.decoratorReply]
  unfold start
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hi
  simp only [specGoal, ← hm] at hi
  rw [← hi]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok marker =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken marker).kind = specTokenKind marker.kind by rfl,
      show specTokenKind .At = .at by rfl,
      show (specToken marker).span.stop = marker.span.stop.val by rfl]
    by_cases hk : specTokenKind marker.kind = .at
    case neg =>
      simp only [ite_eq_right hk, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte, trace.Trace.checkpoint, Std.bind_ok]
    step with trace.Trace.push_entries s.log marker h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    simp only [WP.spec_ok]
    exact call_operand src s { s with log } q ctx marker hm hc h h32 ih
      (full.Extends.append_log hv ht) ht hi.symm

end seedbed_typescript.parser.driver.decorator
