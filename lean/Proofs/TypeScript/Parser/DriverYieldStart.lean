import Proofs.TypeScript.Parser.DriverYieldOperand
import Proofs.TypeScript.Parser.DriverYieldLex
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.yield_expression

open Spec.TypeScript

private theorem if_either {α : Type} (a b : Bool) (x y : α) :
    (if a then x else if b then x else y) = (if a || b then x else y) := by
  cases a <;> cases b <;> rfl

private theorem if_bare {α : Type} (a b : Bool) (x y : α) :
    (if a then x else if b then y else x) = (if a || !b then x else y) := by
  cases a <;> cases b <;> rfl

private theorem bare_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (keyword : token.Token) (hc : q.context = full.project ctx)
    (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (ht : t.log.entries = s.log.entries ++ [trace.blank keyword])
    (hk : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal = .ok (specToken keyword)) :
    publish t ⟨keyword.span, q.context, .YieldExpression none none⟩ ⦃ next u =>
      Delivers src (q.depth.val + 1) (fun r out =>
        dispatch.StagePost (dispatch.CursorValue src.spec q.pos.val) s r out
          (Full.yieldBareReply ctx q.pos.val (specToken keyword))) next u ⦄ := by
  rw [hc]
  apply WP.spec_mono (publish_bare_spec (src := src.spec.bytes) ctx keyword.span ext.2.1 h32
    (reader.scanned_bounds (x := keyword) hk))
  rintro ⟨next, u⟩ ⟨more, log, (⟨rfl, size⟩ | ⟨item, rfl, result⟩)⟩
  · apply Delivers.done
    exact ⟨ext.trans more, Or.inl size⟩
  · apply Delivers.done
    refine ⟨ext.trans more, _, _, _, rfl, Or.inl ⟨item, rfl, result⟩, ?_⟩
    simp [log, ht]

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next t => Delivers src (q.depth.val + 1) (fun r out =>
      dispatch.StagePost (dispatch.CursorValue src.spec q.pos.val) s r out
        (Full.yieldReply src.spec ctx q.pos.val
          (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
            .assignment_expression (ctx.enter .freshAssignment)))) next t ⦄ := by
  unfold start Full.yieldReply
  step with reader.scan_doc_spec src q.pos .Normal s.mode as ⟨item, hi⟩
  simp only [specGoal, ← hm] at hi
  rw [← hi]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨.refl h, rfl⟩
  | Ok keyword =>
    have hk : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal =
        .ok (specToken keyword) := hi.symm
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken keyword).kind = specTokenKind keyword.kind by rfl,
      show specTokenKind .KwYield = .kwYield by rfl,
      show (specToken keyword).span.stop = keyword.span.stop.val by rfl]
    by_cases kw : specTokenKind keyword.kind = .kwYield
    case neg =>
      simp only [ite_eq_right kw, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left kw, Bool.false_eq_true, ↓reduceIte]
    step with reader.scan_doc_spec src keyword.span.stop .Normal s.mode as ⟨item, hn⟩
    simp only [specGoal, ← hm] at hn
    rw [← hn]
    cases item with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨.refl h, rfl⟩
    | Ok next =>
      have hy : q.context.yield_context = ctx.flags.yieldContext := by rw [hc]; rfl
      have ha : q.context.allow_in = ctx.flags.allowIn := by rw [hc]; rfl
      simp only [specScan, hy, same_line_operand_eq, Std.bind_ok, if_either]
      by_cases accept : (ctx.flags.yieldContext || Full.sameLineOperand (specToken next)) = true
      case neg =>
        simp only [ite_eq_right accept, failed, Std.bind_ok, WP.spec_ok]
        apply Delivers.done
        exact ⟨.refl h, rfl, rfl⟩
      simp only [ite_eq_left accept]
      step as ⟨saved, eq⟩
      subst saved
      step with trace.Trace.push_entries s.log keyword h as ⟨r, log, hp⟩
      rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
      · simp only [failed, Std.bind_ok, WP.spec_ok]
        apply Delivers.done
        exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
      let t := { s with log }
      have ext := full.Extends.append_log (s := s) hv ht
      simp only [preceding_line_break_eq, ha, expression_start_eq src s.mode ctx next hm,
        Std.bind_ok, if_bare]
      by_cases bare : ((specToken next).precedingLineBreak ||
          !Full.startsExpressionAt src.spec ctx (specToken next)) = true
      · simp only [ite_eq_left bare]
        exact bare_spec src s t q ctx keyword hc h32 ext ht hk
      simp only [ite_eq_right bare, delegated, kind_eq, Std.bind_ok, decide_eq_true_eq,
        show (specToken next).kind = specTokenKind next.kind by rfl,
        show specTokenKind .Star = .star by rfl]
      by_cases star : specTokenKind next.kind = .star
      case neg =>
        simp only [ite_eq_right star, Operand.pos, full.Request.fresh_assignment_eq,
          Std.bind_ok, WP.spec_ok]
        exact call_operand src s t q ctx keyword none hm hc h h32 ih ext ht hk
          (by intro x hx; cases hx)
      simp only [ite_eq_left star]
      step with trace.Trace.push_entries log next hv as ⟨r, log', hp⟩
      rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv', _, ht'⟩
      · simp only [failed, Std.bind_ok, WP.spec_ok]
        apply Delivers.done
        exact ⟨ext, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from hv))⟩
      simp only [Operand.pos, full.Request.fresh_assignment_eq, Std.bind_ok, WP.spec_ok]
      have grow := ext.trans (full.Extends.append_log (s := t) hv' ht')
      exact call_operand src s { s with log := log' } q ctx keyword (some next)
        hm hc h h32 ih grow (by simp [ht', ht]) hk (by rintro x eq; cases eq; exact hn.symm)

end seedbed_typescript.parser.driver.yield_expression
