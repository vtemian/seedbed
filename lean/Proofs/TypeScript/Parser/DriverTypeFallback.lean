import Proofs.TypeScript.Parser.DriverTypeRecoveryTail
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_fallback

open Spec.TypeScript

private theorem opener_eq (k : token.TokenKind) :
    opener k = ok (Full.recoveryOpener (specTokenKind k)) := by cases k <;> rfl

private theorem recover_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    recover src s q s.log.live ⦃ next u => Delivers src (q.depth.val + 1)
      (cursorReply src s q ctx none
        (Full.recoveryAfter src.spec ctx q.pos.val (calls src q))) next u ⦄ := by
  unfold recover Full.recoveryAfter
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok x =>
    have bounds := (reader.scan_valid (t := specToken x) hs.symm).1.1.bounds
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show (specToken x).span.stop = x.span.stop.val by rfl,
      show specTokenKind .Dot = .dot by rfl]
    by_cases dot : specTokenKind x.kind = .dot
    case neg =>
      have ready : Ready src s s q ctx none := ⟨hm, hc, h, h32, ih, .refl h, by simp,
        Nat.le_refl _, bounds.1.trans bounds.2⟩
      simp only [ite_eq_right dot, ↓reduceIte, yield_expression.preceding_line_break_eq, Std.bind_ok]
      cases (specToken x).precedingLineBreak
      · simp only [Bool.false_eq_true, ↓reduceIte, arguments, Std.bind_ok, WP.spec_ok]
        exact ready.arguments_spec
      · exact ready.decline
    simp only [ite_eq_left dot, Bool.false_eq_true, ↓reduceIte]
    step with trace.Trace.push_entries s.log x h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    have ready : Ready src s { s with log } q ctx (some x) := ⟨hm, hc, h, h32, ih,
      full.Extends.append_log hv ht, ht, bounds.1, bounds.2⟩
    rw [WP.spec_ok]
    exact ready.name_spec

private theorem direct_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    (do let k ← ordinary src s.mode q s.log.live; ok (k, s)) ⦃ next t =>
      Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s (ordinaryReply src q ctx))
        next t ⦄ := by
  apply WP.spec_bind (ordinary_spec src s q ctx hm hc h ih)
  intro k done
  rw [WP.spec_ok]
  exact done

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next t => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Full.primaryReferenceReply src.spec ctx q.pos.val (calls src q))) next t ⦄ := by
  have probe : q.context.type_probe = ctx.flags.typeProbe := by rw [hc]; rfl
  simp only [start, trace.Trace.checkpoint, Std.bind_ok, probe, Full.primaryReferenceReply,
    Full.primaryRecovery, Full.recoveryEnabled]
  cases ctx.flags.typeProbe
  · apply WP.spec_mono (direct_spec src s q ctx hm hc h ih)
    rintro ⟨k, t⟩ go
    exact Delivers.tagged .primary_type "reference" q.pos.val go
  simp only [↓reduceIte]
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .TypeDelimiter s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok x =>
    simp only [specScan, opener_eq, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl]
    cases Full.recoveryOpener (specTokenKind x.kind)
    · apply WP.spec_mono (direct_spec src s q ctx hm hc h ih)
      rintro ⟨k, t⟩ go
      exact Delivers.tagged .primary_type "reference" q.pos.val go
    · apply WP.spec_mono (recover_spec src s q ctx hm hc h h32 ih)
      rintro ⟨k, t⟩ go
      exact Delivers.tagged .primary_type "reference" q.pos.val go

end seedbed_typescript.parser.driver.type_fallback
