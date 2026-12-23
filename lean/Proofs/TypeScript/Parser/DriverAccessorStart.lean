import Proofs.TypeScript.Parser.DriverAccessorTypes
import Proofs.TypeScript.Parser.DriverMemberLook
import Proofs.TypeScript.Parser.FullTypeWord
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.accessor_signature

open Spec.TypeScript

private theorem name_ahead_eq (x : token.Token) :
    name_ahead x.kind = ok (Full.accessorNameAhead (specToken x)) := by
  simp only [name_ahead, kind_eq, Std.bind_ok, member_look.literal_eq, Full.accessorNameAhead,
    show (specToken x).kind = specTokenKind x.kind by rfl,
    show specTokenKind .LeftBracket = .leftBracket by rfl]
  by_cases h : specTokenKind x.kind = .leftBracket <;> simp [h]

theorem keyword_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (kw : token.Token) (getter : Bool)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (lo : kw.span.start.val ≤ kw.span.stop.val) :
    keyword src s q kw getter ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.accessorRead (specSource src) ctx q.pos.val (signature.calls src q.depth)
        getter (Full.accessorHead (specSource src) ctx (specToken kw)))) next u ⦄ := by
  rw [keyword, Full.accessorHead]
  apply WP.spec_bind (scanner.scan_correct src kw.span.stop .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  have stopEq : (specToken kw).span.stop = kw.span.stop.val := rfl
  rw [stopEq, ← hs]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  | Ok x =>
    simp only [specScan, name_ahead_eq, Std.bind_ok]
    cases Full.accessorNameAhead (specToken x) with
    | false =>
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hc, type_word.invalid_escape_eq,
        Std.bind_ok, trace.Trace.checkpoint]
      by_cases escaped : (!ctx.flags.typeProbe &&
          ((specToken kw).flags.fixed || (specToken kw).flags.braced)) = true
      · simp only [ite_eq_left escaped, failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨.refl h, rfl⟩
      simp only [ite_eq_right escaped]
      step with trace.Trace.trace_push_spec s.log kw h as ⟨r, log, hp⟩
      rcases hp with ⟨rfl, rfl, top⟩ | ⟨rfl, hv, _, seen⟩
      · simp only [failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨.refl h,
          Or.inr (top ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
      let child := {q with pos := kw.span.stop}
      have ext : full.Extends s {s with log} := full.Extends.append_log hv seen
      let l : Lead := ⟨q, s.log.live, kw.span, getter⟩
      have ready : Ready src s {s with log} l ctx (specToken kw) kw.span.stop
          { tokens := [specToken kw] } :=
        ⟨hm, hc, h, h32, ih, rfl, ext, rfl, lo, by simp [seen]⟩
      simp only [WP.spec_ok, Full.accessorRead, Full.accessorHeader, Full.accessorStage_bind,
        Full.accessorStage_pure]
      apply Delivers.call (Nat.lt_succ_self _)
        (ih {s with log} child (.Node .PropertyName) ctx rfl hm hc hv)
      intro reply u post
      simp only [driver.resume, resume_signature, resume]
      exact after_name_spec ready u reply post

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .accessor_signature ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_accessor_signature _ rfl, start, Full.accessorReply]
  apply WP.spec_bind (scanner.scan_correct src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  | Ok x =>
    have bounds := primary.scanned_bounds (x := x) hs.symm
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .KwGet = .kwGet by rfl,
      show specTokenKind .KwSet = .kwSet by rfl]
    by_cases get : specTokenKind x.kind = .kwGet
    · simp only [ite_eq_left get]
      exact keyword_spec src s q ctx x true hm hc h h32 ih bounds.1
    simp only [ite_eq_right get]
    by_cases set : specTokenKind x.kind = .kwSet
    · simp only [ite_eq_left set]
      exact keyword_spec src s q ctx x false hm hc h h32 ih bounds.1
    simp only [ite_eq_right set, failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩

end seedbed_typescript.parser.driver.accessor_signature
