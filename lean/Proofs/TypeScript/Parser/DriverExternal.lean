import Proofs.TypeScript.Parser.DriverExternalResult
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.external

open Spec.TypeScript

open module_statement

private theorem begin_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (keyword left : token.Token)
    (lo : keyword.span.start.val ≤ left.span.stop.val)
    (hi : left.span.stop.val ≤ src.spec.bytes.length) :
    «begin» s q keyword left ⦃ k u => delivers src s q
      (if !ctx.flags.typeProbe && ((specToken keyword).flags.fixed || (specToken keyword).flags.braced)
       then .fail (.syntaxError keyword.span.start.val)
       else Initial.prependReply {tokens := [specToken keyword, specToken left]}
         (Full.externalOperand src.spec ctx keyword.span.start.val left.span.stop.val
           (calls src q .module_specifier ctx left.span.stop.val))) k u ⦄ := by
  simp only [«begin», hc, type_word.invalid_escape_eq, Std.bind_ok, trace.Trace.checkpoint]
  split
  next =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  next =>
    step with trace.Trace.push_entries s.log keyword h as ⟨a, one, first⟩
    rcases first with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    have firstExt : full.Extends s {s with log := one} := full.Extends.append_log hv ht
    step with trace.Trace.push_entries one left hv as ⟨b, two, last⟩
    rcases last with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hw, _, hu⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨firstExt, Or.inr (hmax ▸ (show two.live.val ≤ two.slots.val.length from hv))⟩
    let t := {s with log := two}
    let lead : Lead := ⟨q, s.log.live, keyword.span.start⟩
    let tr : Initial.Derivation := {tokens := [specToken keyword, specToken left]}
    have ready : Ready src s t lead ctx left.span.stop tr :=
      ⟨hm, hc, h, h32, ih, rfl, firstExt.trans (full.Extends.append_log hw hu), lo, hi,
        by simp [t, tr, hu, ht]⟩
    rw [WP.spec_ok, ← hc]
    refine Delivers.call (Nat.lt_succ_self _)
      (ih.cursorNode (q := {q with pos := left.span.stop}) (s := t) .ModuleSpecifier rfl hm hc hw) ?_
    intro r out result
    rw [driver.resume, resume_module]
    exact resume_spec ready r result

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ k u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .external_module_reference ctx q.pos.val)) k u ⦄ := by
  rw [Full.run_incremental_external_module_reference _ rfl, Full.externalReference, start]
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro head hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases head with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  | Ok kw =>
    simp only [kind_ne, Std.bind_ok, specScan, show specTokenKind .KwRequire = .kwRequire by rfl,
      show specTokenKind kw.kind = (specToken kw).kind by rfl]
    by_cases hk : (specToken kw).kind = .kwRequire
    case neg =>
      simp only [ite_eq_right hk, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (reader.scan_doc_spec src kw.span.stop .Normal s.mode)
    intro next hn
    simp only [specGoal, ← hm] at hn
    rw [show (specToken kw).span.stop = kw.span.stop.val by rfl, ← hn]
    cases next with
    | Err =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    | Ok left =>
      simp only [specScan, show specTokenKind .LeftParen = .leftParen by rfl,
        show specTokenKind left.kind = (specToken left).kind by rfl]
      by_cases good : (specToken left).kind = .leftParen
      case neg =>
        simp only [ite_eq_right good, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨.refl h, rfl, rfl⟩
      simp only [ite_eq_left good, Bool.false_eq_true, ↓reduceIte]
      have hkw := (reader.scanned_bounds (x := kw) hs.symm).1
      have hl := (reader.scan_valid (t := specToken left) hn.symm).1.1.bounds
      apply WP.spec_mono (begin_spec src s q ctx hm hc h h32 ih kw left (hkw.trans hl.1) hl.2)
      rintro ⟨k, u⟩ result
      exact result.tagged _ _ _

end seedbed_typescript.parser.driver.external
