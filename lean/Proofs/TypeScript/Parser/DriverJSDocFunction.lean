import Proofs.TypeScript.Parser.DriverJSDocReturn
import Proofs.TypeScript.Parser.FullTypeWord
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsdoc

open Spec.TypeScript

private theorem parens_spec (src : reader.Input) [src.Fresh] (mode : token.Mode) (ctx : Initial.Context)
    (pos : Usize) (hm : ctx.mode = specMode mode) :
    parens src mode pos ⦃ r => r = Full.jsdocParens src.spec ctx pos.val ⦄ := by
  unfold parens Full.jsdocParens
  apply WP.spec_bind (reader.scan_doc_spec src pos .Normal mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err => rw [WP.spec_ok]; rfl
  | Ok x =>
    simp only [specScan, kind_eq, WP.spec_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .LeftParen = .leftParen by rfl]
    cases x.kind <;> rfl

private theorem reference_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (kw : token.Token) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal = .ok (specToken kw)) :
    reference s (full.project ctx) kw ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (.hit (Full.Node.jsdocReference ctx (specSpan kw.span)) kw.span.stop.val
        ⟨[specToken kw], [⟨.jsdoc_function_type, "reference", q.pos.val, kw.span.stop.val⟩]⟩))
      next u ⦄ := by
  unfold reference
  step with trace.Trace.push_entries s.log kw h as ⟨r, log, hp⟩
  rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
  · simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
  let t := { s with log }
  let node : full.Node := ⟨kw.span, full.project ctx, .JsDocFunctionReference⟩
  have hd : full.decodeNode src.spec (full.decode src.spec t.nodes.val) node =
      some (Full.Node.jsdocReference ctx (specSpan kw.span)) := by
    have bounds : node.span.start.val ≤ node.span.stop.val ∧
        node.span.stop.val ≤ src.spec.bytes.length := reader.scanned_bounds (x := kw) hs
    rw [full.decodeNode, ite_eq_left bounds]
    rfl
  have ext : full.Extends s t := full.Extends.append_log hv ht
  apply WP.spec_mono (driver.publish_spec (s := t) hv h32 hd rfl)
  rintro ⟨next, u⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨p, rfl, rel⟩)⟩
  · exact Delivers.done ⟨ext.trans more, Or.inl size⟩
  apply Delivers.done
  refine ⟨ext.trans more, _, _, _, rfl, ⟨p, rfl, rel⟩, ?_⟩
  simp [same, t, ht]

private theorem call_parameters (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (kw : token.Token) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) (ext : full.Extends s t)
    (ht : t.log.entries = s.log.entries ++ [trace.blank kw])
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal = .ok (specToken kw)) :
    Delivers src (q.depth.val + 1) (nodePost src s
      (Full.jsdocSignatureReply src.spec ctx q.pos.val (specToken kw)
        (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val)))
      (.Call (.Delimited .JsdocParameters) { q with pos := kw.span.stop }
        (.Types (.DocSignature ⟨q, s.log.live, kw.span⟩))) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t { q with pos := kw.span.stop } (.Delimited .JsdocParameters) ctx rfl
      (hm.trans (congrArg specMode ext.1.symm)) hc ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.DelimitedValue src.spec) t r u
    (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
      .jsdoc_parameters ctx kw.span.stop.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  simp only [Full.jsdocSignatureReply,
    show (specToken kw).span.stop = kw.span.stop.val by rfl]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [resume, resume_type, after_parameters]
      exact pending_spec h grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [resume, resume_type, after_parameters, failed, Std.bind_ok, WP.spec_ok] <;>
        apply Delivers.done <;> refine ⟨grow, ?_⟩
      case Miss => rw [reply.2]; rfl
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨ps, _, body, hit, ⟨span, items, rfl, rel⟩, tokens⟩ := reply
    have bounds := reader.scanned_bounds (x := kw) hs
    have progress := Full.Read.incremental_progress (r := .jsdoc_parameters) rfl bounds.2 hit
    have ready : Returning src s u ⟨q, s.log.live, kw.span⟩ ctx kw items ps body span.stop :=
      ⟨hm.trans (congrArg specMode grow.1.symm), hc, rfl, h, h32, ih, rfl, grow, rel.inner,
        bounds.1.trans (rel.cursor ▸ progress.1.le), rel.bound, by simp [tokens, ht]⟩
    rw [hit, rel.cursor]
    exact result_spec ready

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .jsdoc_function_type ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_jsdoc_function_type _ rfl, Full.jsdocFunctionReply]
  unfold start
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok kw =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken kw).kind = specTokenKind kw.kind by rfl,
      show specTokenKind .KwFunction = .kwFunction by rfl,
      show (specToken kw).span.stop = kw.span.stop.val by rfl]
    by_cases hk : specTokenKind kw.kind = .kwFunction
    case neg =>
      simp only [ite_eq_right hk, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (parens_spec src s.mode ctx kw.span.stop hm)
    intro yes hy
    rw [← hy]
    cases yes
    · simp only [Bool.false_eq_true, ↓reduceIte, hc]
      exact reference_spec src s q ctx kw h h32 hs.symm
    have invalid := type_word.invalid_escape_eq ctx kw
    rw [← hc] at invalid
    simp only [↓reduceIte, invalid, Std.bind_ok]
    cases (!ctx.flags.typeProbe && ((specToken kw).flags.fixed || (specToken kw).flags.braced))
    case true =>
      simp only [↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl⟩
    simp only [Bool.false_eq_true, ↓reduceIte, trace.Trace.checkpoint, Std.bind_ok]
    step with trace.Trace.push_entries s.log kw h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    simp only [WP.spec_ok]
    exact call_parameters src s { s with log } q ctx kw hm hc h h32 ih
      (full.Extends.append_log hv ht) ht hs.symm

end seedbed_typescript.parser.driver.jsdoc
