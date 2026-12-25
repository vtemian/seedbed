import Proofs.TypeScript.Parser.DriverSignatureTail
import Proofs.TypeScript.Parser.FullTypeWord
import Spec.TypeScript.Full.CallSignatureRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.signature

open Spec.TypeScript

private theorem empty_prepend (a : Initial.Reply Full.Node) :
    Initial.prependReply {} a = a := by
  cases a <;> simp [Initial.prependReply, Initial.Derivation.append]

theorem construct_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (kw : token.Token)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (lo : kw.span.start.val ≤ kw.span.stop.val) :
    construct src s q kw ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.constructSignatureReply src.spec ctx q.pos.val
        (calls src q.depth) (specToken kw))) next u ⦄ := by
  rw [construct, Full.constructSignatureReply]
  apply WP.spec_bind (reader.scan_doc_spec src kw.span.stop .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  have stopEq : (specToken kw).span.stop = kw.span.stop.val := rfl
  rw [stopEq, ← hs]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  | Ok x =>
    simp only [specScan, ahead_eq, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl]
    cases Full.signatureAhead (specTokenKind x.kind) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    | true =>
      simp only [↓reduceIte, hc, type_word.invalid_escape_eq,
        Std.bind_ok, trace.Trace.checkpoint]
      by_cases escaped : (!ctx.flags.typeProbe &&
          ((specToken kw).flags.fixed || (specToken kw).flags.braced)) = true
      · simp only [ite_eq_left escaped, failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨.refl h, rfl⟩
      simp only [ite_eq_right escaped]
      step with trace.Trace.push_entries s.log kw h as ⟨r, log, hp⟩
      rcases hp with ⟨rfl, rfl, top⟩ | ⟨rfl, hv, _, seen⟩
      · simp only [failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨.refl h,
          Or.inr (top ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
      simp only
      let child := {q with pos := kw.span.stop}
      have ext : full.Extends s {s with log} := full.Extends.append_log hv seen
      apply WP.spec_bind (tail_spec src s {s with log} {child with context := full.project ctx} .Construct kw.span.start ctx
        (Full.Node.signature ctx (some (specToken kw))) {tokens := [specToken kw]} hm rfl h h32 ih
        ext (by simp [seen]) (.construct rfl) lo)
      intro next result
      rw [WP.spec_ok]
      refine Delivers.tagged _ _ _ ?_
      exact result

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .call_signature ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_call_signature _ rfl, start, Full.callSignatureReply]
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok x =>
    have bounds := reader.scanned_bounds (x := x) hs.symm
    simp only [specScan, ahead_eq, Std.bind_ok, trace.Trace.checkpoint,
      show (specToken x).kind = specTokenKind x.kind by rfl]
    cases Full.signatureAhead (specTokenKind x.kind) with
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (tail_spec src s s q .Call q.pos ctx (Full.Node.signature ctx none) {}
        hm hc h h32 ih (.refl h) (by simp) .call (Nat.le_refl _))
      intro next result
      rw [WP.spec_ok]
      rw [empty_prepend] at result
      exact Delivers.tagged .call_signature "call" q.pos.val result
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, kind_eq, Std.bind_ok, decide_eq_true_eq,
        show specTokenKind .KwNew = .kwNew by rfl]
      by_cases key : specTokenKind x.kind = .kwNew
      · simp only [ite_eq_left key]
        exact construct_spec src s q ctx x hm hc h h32 ih bounds.1
      simp only [ite_eq_right key, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩

end seedbed_typescript.parser.driver.signature
