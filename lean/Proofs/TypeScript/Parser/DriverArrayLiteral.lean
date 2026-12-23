import Proofs.TypeScript.Parser.DriverArrayLiteralClose
import Proofs.TypeScript.Parser.DriverYieldLex
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.array

open Spec.TypeScript

private theorem after_elements_spec (src : Slice U8) (s t u : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (left : token.Token) (multi : Bool) (r : Reply)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (ht : t.log.tokens = s.log.tokens ++ [left]) (lo : left.span.start.val ≤ left.span.stop.val)
    (post : dispatch.StagePost (dispatch.ItemsValue (specSource src)) t r u
      (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
        .array_elements ctx left.span.stop.val)) :
    after_elements src u ⟨s.log.live, left.span, q.context, multi⟩ r ⦃ next out =>
      Delivers src (q.depth.val + 1) (nodePost src s
        (Initial.markReply .array_literal "brackets" q.pos.val
          (Initial.prependReply {tokens := [specToken left]}
            (Full.arrayLiteralFinish (specSource src) ctx left.span.start.val multi
              (Initial.cutReply left.span.stop.val
                (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
                  .array_elements ctx left.span.stop.val)))))) next out ⦄ := by
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [after_elements]
      apply WP.spec_bind (trace.Trace.rollback h grow.2.1 grow.2.2.2)
      rintro log ⟨valid, _, tokens⟩
      rw [WP.spec_ok]
      apply Delivers.done
      exact ⟨⟨grow.1, valid, grow.2.2.1, by simp [tokens]⟩, tokens, by rw [reply.2]; rfl⟩
    | Parse e =>
      cases e <;> simp only [after_elements, failed, Std.bind_ok, WP.spec_ok] <;>
        apply Delivers.done <;> refine ⟨grow, ?_⟩
      case Miss => rw [reply.2]; rfl
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨v, stop, tr, hit, ⟨items, rfl, rel⟩, tokens⟩ := reply
    have start : left.span.stop.val = items.span.start.val :=
      (congrArg Span.start (Full.incremental_array_elements_span hit)).symm.trans
        (congrArg Span.start rel.span)
    have lower : left.span.start.val ≤ items.span.stop.val := by
      apply Nat.le_trans lo
      rw [start]
      exact rel.bounds.1
    rw [hit, rel.1]
    simp only [Initial.cutReply, Full.arrayLiteralFinish_hit, Full.prependReply_append]
    let head : Literal := ⟨s.log.live, left.span, q.context, multi⟩
    apply WP.spec_mono (close_spec src u head items ctx (v := v)
      (hm.trans (congrArg specMode grow.1.symm)) hc grow.2.1 h32 lower ⟨rfl, rel.2⟩)
    rintro ⟨next, out⟩ ⟨result, rfl, closed⟩
    apply Delivers.done
    apply dispatch.StagePost.tagged
    refine dispatch.StagePost.prepend grow ?_ Full.arrayLiteralClose_committed
      Full.arrayLiteralClose_settled closed
    simp [tokens, ht, Initial.Derivation.append]

theorem literal_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    literal src s q ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .array_literal ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_array_literal _ rfl, Full.arrayLiteralReply]
  unfold literal
  apply WP.spec_bind (scanner.scan_correct src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨.refl h, rfl⟩
  | Ok left =>
    have bounds := primary.scanned_bounds (x := left) hs.symm
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken left).kind = specTokenKind left.kind by rfl,
      show specTokenKind .LeftBracket = .leftBracket by rfl,
      show (specToken left).span.stop = left.span.stop.val by rfl]
    by_cases hl : specTokenKind left.kind = .leftBracket
    case neg =>
      simp only [ite_eq_right hl, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left hl, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (scanner.scan_correct src left.span.stop .Normal s.mode)
    intro peek hp
    simp only [specGoal, ← hm] at hp
    rw [← hp]
    cases peek with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨.refl h, rfl⟩
    | Ok first =>
      simp only [specScan, trace.Trace.checkpoint, yield_expression.preceding_line_break_eq, Std.bind_ok]
      step with trace.Trace.trace_push_spec s.log left h as ⟨r, log, pushed⟩
      rcases pushed with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
      · simp only [failed, Std.bind_ok, WP.spec_ok]
        apply Delivers.done
        exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
      let t := { s with log }
      let child := { q with pos := left.span.stop }
      rw [WP.spec_ok]
      apply Delivers.call (Nat.lt_succ_self _)
        (ih t child (.Items .ArrayElements) ctx rfl hm hc hv)
      intro reply u post
      rw [resume]
      exact after_elements_spec src s t u q ctx left (specToken first).precedingLineBreak
        reply hm hc h h32 (full.Extends.append_log hv ht) ht bounds.1 post

end seedbed_typescript.parser.driver.array
