import Proofs.TypeScript.Parser.DriverAssertionOperand
import Proofs.TypeScript.Parser.DriverCursorRead
import Proofs.TypeScript.Parser.TokenEq
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.unary

open Spec.TypeScript

private theorem close_assertion (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (left : token.Token) (x : dispatch.Value) (p : cursor.Read) (ty : Full.Node)
    (first : Initial.Derivation) (hm : ctx.mode = specMode t.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) (ext : full.Extends s t)
    (unpacked : cursor.unpack x = ok (some p))
    (lo : left.span.start.val ≤ p.stop.val)
    (hty : full.Means src.spec t p.node.id ty)
    (ht : trace.view t.log.entries =
      trace.view s.log.entries ++ (Full.HintReport.atom (specToken left) ++ first.observed)) :
    asserted_type src t ⟨s.log.live, left.span.start, { q with pos := left.span.stop }⟩
      (.Ok x) ⦃ next u => Delivers src (q.depth.val + 1) (nodePost src s
        (Full.assertionClose src.spec ctx q.pos.val (specToken left) ty p.stop.val first
          (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
            .unary_expression ctx))) next u ⦄ := by
  simp only [asserted_type, unpacked, Std.bind_ok, Full.assertionClose]
  apply WP.spec_bind (reader.scan_doc_spec src p.stop .TypeDelimiter t.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨ext, rfl⟩
  | Ok right =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken right).kind = specTokenKind right.kind by rfl,
      show specTokenKind .Greater = .greater by rfl,
      show (specToken right).span.stop = right.span.stop.val by rfl]
    by_cases close : specTokenKind right.kind = .greater
    case neg =>
      simp only [ite_eq_right close, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨ext, rfl⟩
    simp only [ite_eq_left close, Bool.false_eq_true, ↓reduceIte]
    step with trace.Trace.push_entries t.log right ext.2.1 as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, appended⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨ext, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from ext.2.1))⟩
    have bounds := (reader.scan_valid (t := specToken right) hs.symm).1.1.bounds
    have more := full.Extends.append_log (s := t) hv appended
    simp only [WP.spec_ok]
    exact call_asserted_operand src s { t with log } q ctx left right p.node.id ty first hm hc h h32 ih
      (ext.trans more) (lo.trans bounds.1) bounds.2 hty (by simp [appended, ht])

private theorem call_asserted_type (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (left : token.Token) (hm : ctx.mode = specMode t.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) (ext : full.Extends s t)
    (ht : t.log.entries = s.log.entries ++ [trace.blank left])
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal = .ok (specToken left)) :
    Delivers src (q.depth.val + 1) (nodePost src s
      (Full.assertionAfterType src.spec ctx q.pos.val (specToken left)
        (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
          .type ctx left.span.stop.val)
        (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
          .unary_expression ctx)))
      (.Call (.Node .«Type») { q with pos := left.span.stop }
        (.AssertionType ⟨s.log.live, left.span.start, { q with pos := left.span.stop }⟩)) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (ih.cursorNode (q := { q with pos := left.span.stop }) .«Type» rfl hm hc ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue src.spec left.span.stop.val) t r u
    (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
      .type ctx left.span.stop.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [resume, asserted_type]
      exact pending_spec h grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [resume, asserted_type, failed, Std.bind_ok, WP.spec_ok]
      case Exhausted =>
        rw [reply]
        exact exhausted_spec h grow
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case Miss => rw [reply.2]; rfl
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨ty, _, first, hit, rel, tokens⟩ := reply
    have bounds := reader.scanned_bounds (x := left) hs
    have progress := Full.Read.incremental_progress (r := .type) rfl bounds.2 hit
    obtain ⟨p, unpacked, valid⟩ := cursor.unpack_spec rel progress.1.le
    rw [hit, valid.end_eq]
    simp only [resume, Full.assertionAfterType, Initial.cutReply]
    exact close_assertion src s u q ctx left x p ty first (by rw [more.1]; exact hm) hc h h32 ih grow
      unpacked (bounds.1.trans (valid.lo.trans valid.gap)) valid.node_rel.2.2 (by simp [tokens, ht])

theorem assertion_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    assertion src s q ⦃ next u => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .type_assertion ctx q.pos.val)) next u ⦄ := by
  rw [Full.run_incremental_type_assertion _ rfl, reader.Input.typed_eq]
  cases js : src.javascript
  case some =>
    rw [show assertion src s q = ok (.Done missed, s) by
      simp [assertion, js, core.option.Option.is_some, failed, missed], WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  rw [ite_eq_left (by rfl), Full.assertionEntry]
  obtain ⟨mode, l, nodes⟩ := s
  cases mode with
  | Tsx =>
    have mode : ctx.mode = .tsx := hm
    rw [ite_eq_left mode]
    rw [show assertion src ⟨.Tsx, l, nodes⟩ q =
      ok (.Done (.Err (.Parse .Miss)), ⟨.Tsx, l, nodes⟩) by
        simp [assertion, js, core.option.Option.is_some, failed], WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  | Ts =>
    let s : full.Parser := ⟨.Ts, l, nodes⟩
    have mode : ctx.mode = specMode .Ts := hm
    have ts : ctx.mode ≠ .tsx := by rw [mode]; decide
    simp only [assertion, js, core.option.Option.is_some, Option.isSome, Bool.false_eq_true,
      ↓reduceIte, ite_eq_right ts, Std.bind_ok]
    apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal .Ts)
    intro item hs
    simp only [specGoal, ← mode] at hs
    rw [← hs]
    cases item with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl⟩
    | Ok left =>
      simp only [specScan, kind_ne, Std.bind_ok,
        show (specToken left).kind = specTokenKind left.kind by rfl,
        show specTokenKind .Less = .less by rfl,
        show (specToken left).span.stop = left.span.stop.val by rfl]
      by_cases angle : specTokenKind left.kind = .less
      case neg =>
        simp only [ite_eq_right angle, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨.refl h, rfl, rfl⟩
      simp only [ite_eq_left angle, Bool.false_eq_true, ↓reduceIte, trace.Trace.checkpoint, Std.bind_ok]
      step with trace.Trace.push_entries s.log left h as ⟨r, log, hp⟩
      rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
      · simp only [failed, Std.bind_ok, WP.spec_ok]
        apply Delivers.done
        exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
      simp only [WP.spec_ok]
      exact call_asserted_type src s { s with log } q ctx left hm hc h h32 ih
        (full.Extends.append_log hv ht) ht hs.symm

end seedbed_typescript.parser.driver.unary
