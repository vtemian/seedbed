import Proofs.TypeScript.Parser.DriverPending
import Proofs.TypeScript.Parser.DriverYieldLex
import Spec.TypeScript.Full.UpdateOperandRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.unary

open Spec.TypeScript

theorem update_op_eq (k : token.TokenKind) :
    update_op k = ok (Full.updateOp (specTokenKind k)).isSome := by
  simp only [update_op, kind_eq, Std.bind_ok, decide_eq_true_eq]
  cases k <;> rfl

private theorem publish_postfix (src : Slice U8) (s u : full.Parser) (ctx : Initial.Context)
    (depth : Nat) (item : full.Parsed) (v : Full.Node) (x : token.Token) (op : Full.UpdateOp)
    (tr : Initial.Derivation) (h32 : U32.max < Usize.max) (ext : full.Extends s u)
    (rel : full.NodeRel (specSource src) u item v item.span.stop.val)
    (progress : item.span.stop.val < x.span.stop.val ∧ x.span.stop.val ≤ (specSource src).length)
    (key : specTokenKind x.kind = op.kind)
    (tokens : u.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens) :
    publish u ⟨⟨item.span.start, x.span.stop⟩, full.project ctx,
      .PostfixUnaryExpression x.kind item.id⟩ ⦃ next out =>
      Delivers src depth (nodePost src s
        (.hit (op.postNode ctx (specToken x) v) x.span.stop.val tr)) next out ⦄ := by
  let node : full.Node := ⟨⟨item.span.start, x.span.stop⟩, full.project ctx,
    .PostfixUnaryExpression x.kind item.id⟩
  have limits := rel.2.2.bounds
  rw [rel.2.1] at limits
  have bounds : node.span.start.val ≤ node.span.stop.val ∧
      node.span.stop.val ≤ (specSource src).length :=
    ⟨limits.1.trans progress.1.le, progress.2⟩
  have decode : full.decodeNode (specSource src) (full.decode (specSource src) u.nodes.val)
      node = some (op.postNode ctx (specToken x) v) := by
    have means := rel.2.2
    unfold full.Means at means
    rw [full.decodeNode, ite_eq_left bounds]
    simp only [node, means]
    change full.decodePostfix x.kind v (specSpan node.span) (full.fullFlags (full.project ctx)) = _
    rw [full.decodePostfix, key, dite_eq_left op.postfixKind, Full.UpdateOp.postNode, rel.2.1]
    rfl
  have span : (op.postNode ctx (specToken x) v).span = specSpan node.span := by
    rw [Full.UpdateOp.postNode, rel.2.1]
    rfl
  apply WP.spec_mono (driver.publish_spec (s := u) ext.2.1 h32 decode span)
  rintro ⟨next, out⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨p, rfl, result⟩)⟩
  · apply Delivers.done
    exact ⟨ext.trans grow, Or.inl size⟩
  · apply Delivers.done
    exact ⟨ext.trans grow, _, _, tr, rfl, ⟨p, rfl, result⟩, by rw [same]; exact tokens⟩

private theorem postfix_spec (src : Slice U8) (s u : full.Parser) (ctx : Initial.Context)
    (pos depth : Nat) (item : full.Parsed) (v : Full.Node) (tr : Initial.Derivation)
    (hm : ctx.mode = specMode s.mode) (h32 : U32.max < Usize.max) (ext : full.Extends s u)
    (rel : full.NodeRel (specSource src) u item v item.span.stop.val)
    (tokens : u.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens) :
    unary.postfix src u (full.project ctx) (.Ok (.Node item)) ⦃ next out =>
      Delivers src depth (nodePost src s (Full.updateFinish (specSource src) ctx pos
        (.hit v item.span.stop.val tr))) next out ⦄ := by
  have mode := hm.trans (congrArg specMode ext.1.symm)
  simp only [unary.postfix, Full.updateFinish, Initial.markReply]
  apply WP.spec_bind (scanner.scan_correct src item.span.stop .Normal u.mode)
  intro result hs
  simp only [specGoal, ← mode] at hs
  rw [← hs]
  cases result with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨ext, rfl⟩
  | Ok x =>
    have scan : Initial.scan (specSource src) item.span.stop.val .normal ctx.mode =
        .ok (specToken x) := hs.symm
    simp only [specScan, yield_expression.preceding_line_break_eq, update_op_eq, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl]
    cases (specToken x).precedingLineBreak
    case true =>
      simp only [↓reduceIte, WP.spec_ok]
      apply Delivers.done
      exact ⟨ext, _, _, _, rfl, ⟨item, rfl, rel⟩, tokens⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hop : Full.updateOp (specTokenKind x.kind) with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      apply Delivers.done
      exact ⟨ext, _, _, _, rfl, ⟨item, rfl, rel⟩, tokens⟩
    | some op =>
      have key := Full.updateOp_kind hop
      have ne : (specToken x).kind ≠ .eof := fun eq => op.not_eof (key.symm.trans eq)
      have progress := Initial.scan_progress scan ne
      simp only [Option.isSome_some, ↓reduceIte]
      step with trace.Trace.trace_push_spec u.log x ext.2.1 as ⟨r, log, push⟩
      rcases push with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
      · simp only [failed, Std.bind_ok, WP.spec_ok]
        apply Delivers.done
        exact ⟨ext, Or.inr (hmax ▸ (show u.log.live.val ≤ u.log.slots.val.length from ext.2.1))⟩
      have grow := full.Extends.append_log (s := u) hv ht
      refine publish_postfix src s {u with log} ctx depth item v x op _ h32 (ext.trans grow)
        (rel.grow grow) progress key ?_
      simp [ht, tokens, Initial.Derivation.append]

theorem update_operand_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    Delivers src (q.depth.val + 1) (nodePost src s
      (Full.updateFinish (specSource src) ctx q.pos.val
        (Initial.run (Full.incremental Full.driverRules) (specSource src)
          q.depth.val .left_hand_side ctx q.pos.val)))
      (.Call (.Node .LeftHandSide) q (.UpdateOperand q.context)) s := by
  apply Delivers.call (Nat.lt_succ_self _) (ih s q (.Node .LeftHandSide) ctx rfl hm hc h)
  intro r u post
  change dispatch.StagePost (NodeValue (specSource src)) s r u
    (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .left_hand_side ctx q.pos.val) at post
  obtain ⟨ext, reply⟩ := post
  cases r with
  | Err err =>
    simp only [resume, unary.postfix, WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases err with
    | Pending d => exact ⟨reply.1, by rw [reply.2]; rfl⟩
    | Parse e =>
      cases e
      case Miss => exact ⟨reply.1, by rw [reply.2]; rfl⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨v, stop, tr, hit, ⟨item, rfl, rel⟩, tokens⟩ := reply
    rw [hit, rel.1, hc]
    exact postfix_spec src s u ctx q.pos.val (q.depth.val + 1) item v tr hm h32 ext
      ⟨rfl, rel.2⟩ tokens

end seedbed_typescript.parser.driver.unary
