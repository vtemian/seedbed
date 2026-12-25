import Proofs.TypeScript.Parser.DriverInferName
import Proofs.TypeScript.Parser.DriverInferReview
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.infer

open Spec.TypeScript

private theorem after_keyword (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (kw : token.Token)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (ht : t.log.entries = s.log.entries ++ [trace.blank kw])
    (lo : kw.span.start.val ≤ kw.span.stop.val) :
    (do
      let (r, u) ← read_name src t {q with pos := kw.span.stop}
      match r with
      | .Ok p =>
        let mark ← trace.Trace.checkpoint u.log
        constraint src u ⟨q, s.log.live, kw.span.start, p, mark⟩
      | .Err e =>
        let next ← failed e
        ok (next, u))
      ⦃ next u => Delivers src (q.depth.val + 1) (nodePost src s
        (Full.inferAfterName src.spec ctx q.pos.val (specToken kw)
          (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val)
          (Full.inferNameReply src.spec ctx kw.span.stop.val q.depth.val))) next u ⦄ := by
  apply WP.spec_bind (read_name_spec src t {q with pos := kw.span.stop} ctx hm hc ext.2.1 h32)
  rintro ⟨r, u⟩ ⟨more, reply⟩
  have grow := ext.trans more
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    cases e
    case Miss => exact False.elim (Full.inferName_committed reply.2)
    all_goals
      apply Delivers.done
      refine ⟨grow, ?_⟩
    case TooLarge => exact reply
    all_goals rw [reply]; rfl
  | Ok p =>
    obtain ⟨ident, _, first, hit, ⟨rfl, span, means⟩, tokens⟩ := reply
    have progress := Full.inferName_bounds hit
    let head : Head := ⟨q, s.log.live, kw.span.start, p, u.log.live⟩
    have ready : Ready src s u head ctx (specToken kw) ident first :=
      ⟨hm.trans (congrArg specMode more.1.symm), hc, h, h32, ih, rfl, grow, rfl,
        ⟨rfl, span, means⟩, lo.trans progress.1, rfl, by simp [tokens, ht]⟩
    rw [hit]
    simp only [trace.Trace.checkpoint, Std.bind_ok]
    exact ready.constraint_spec

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .infer_type ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_infer_type _ rfl, Full.inferTypeReply, start]
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok kw =>
    have bounds := reader.scanned_bounds (x := kw) hs.symm
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken kw).kind = specTokenKind kw.kind by rfl,
      show specTokenKind .KwInfer = .kwInfer by rfl]
    by_cases key : specTokenKind kw.kind = .kwInfer
    case neg =>
      simp only [ite_eq_right key, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left key, Bool.false_eq_true, ↓reduceIte, hc,
      type_word.invalid_escape_eq, Std.bind_ok]
    by_cases escaped : (!ctx.flags.typeProbe &&
        ((specToken kw).flags.fixed || (specToken kw).flags.braced)) = true
    · simp only [ite_eq_left escaped, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl⟩
    simp only [ite_eq_right escaped, trace.Trace.checkpoint, Std.bind_ok]
    step with trace.Trace.push_entries s.log kw h as ⟨r, log, pushed⟩
    rcases pushed with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    simpa only [hc, trace.Trace.checkpoint, Std.bind_ok] using! after_keyword src s {s with log} q ctx kw hm hc h h32 ih
      (full.Extends.append_log hv ht) ht bounds.1

end seedbed_typescript.parser.driver.infer
