import Proofs.TypeScript.Parser.DriverCursorCut
import Proofs.TypeScript.Parser.TokenEq
import Spec.TypeScript.Full.SignatureReturnRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.returns

open Spec.TypeScript

private theorem delimiter_eq (k : token.TokenKind) :
    delimiter k = ok (decide (specTokenKind k = .arrow ∨ specTokenKind k = .colon)) := by
  simp only [delimiter, kind_eq, Std.bind_ok, decide_eq_true_eq,
    show specTokenKind .Arrow = .arrow by rfl, show specTokenKind .Colon = .colon by rfl]
  by_cases arrow : specTokenKind k = .arrow <;> simp [arrow]

theorem signature_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    signature src s q ⦃ next t => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .signature_return ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_signature_return _ rfl, Full.signatureReturnReply]
  unfold signature
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok x =>
    simp only [specScan, delimiter_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show (specToken x).span.stop = x.span.stop.val by rfl]
    by_cases valid : specTokenKind x.kind = .arrow ∨ specTokenKind x.kind = .colon
    case neg =>
      simp only [ite_eq_right valid, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left valid, trace.Trace.checkpoint, Std.bind_ok]
    step with trace.Trace.push_entries s.log x h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    simp only [WP.spec_ok]
    let t := { s with log }
    let child : full.Request := ⟨x.span.stop, q.depth, { q.context with allow_conditional_type := true }⟩
    have project : child.context = full.project (ctx.enter .signatureReturn) := by
      simp only [child, hc]
      rfl
    have mode : (ctx.enter .signatureReturn).mode = specMode t.mode :=
      (Initial.Context.enter_mode _ _).trans hm
    have ext : full.Extends s t := full.Extends.append_log hv ht
    refine Delivers.tagged _ _ _ ?_
    exact Delivers.cursor_cut (q := child) (reader.scan_valid (t := specToken x) hs.symm).1.1.bounds.1
      { tokens := [specToken x] } h ext (by simp [ht])
      (ih t child (.Node .TypeOrPredicate) (ctx.enter .signatureReturn) rfl mode project hv)

theorem annotation_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    annotation src s.mode q ⦃ next => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .return_annotation ctx q.pos.val)) next s ⦄ := by
  rw [Full.run_incremental_return_annotation _ rfl, Full.returnAfterReply]
  unfold annotation
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok x =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .Colon = .colon by rfl]
    by_cases colon : specTokenKind x.kind = .colon
    case neg =>
      simp only [ite_eq_right colon, ↓reduceIte, failed, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left colon, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact Delivers.forward (ih s q (.Node .SignatureReturn) ctx rfl hm hc h)

end seedbed_typescript.parser.driver.returns
