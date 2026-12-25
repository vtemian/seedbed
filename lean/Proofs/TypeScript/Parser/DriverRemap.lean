import Proofs.TypeScript.Parser.DriverCursorCut
import Proofs.TypeScript.Parser.FullTypeWord
import Spec.TypeScript.Full.MappedPartsRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.mapped_parameter

open Spec.TypeScript

theorem remap_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    remap src s q ⦃ next t => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .remap ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_remap _ rfl, Full.remapReply, remap]
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok kw =>
    have invalid := type_word.invalid_escape_eq ctx kw
    rw [← hc] at invalid
    simp only [specScan, kind_ne, invalid, Std.bind_ok,
      show (specToken kw).kind = specTokenKind kw.kind by rfl,
      show specTokenKind .KwAs = .kwAs by rfl,
      show (specToken kw).span.stop = kw.span.stop.val by rfl]
    by_cases key : specTokenKind kw.kind = .kwAs
    case neg =>
      simp only [ite_eq_right key, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left key, Bool.false_eq_true, ↓reduceIte]
    by_cases escaped : (!ctx.flags.typeProbe &&
        ((specToken kw).flags.fixed || (specToken kw).flags.braced)) = true
    · simp only [ite_eq_left escaped, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl⟩
    simp only [ite_eq_right escaped, trace.Trace.checkpoint, Std.bind_ok]
    step with trace.Trace.push_entries s.log kw h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    rw [WP.spec_ok]
    let child := {q with pos := kw.span.stop}
    let t := {s with log}
    have ext := full.Extends.append_log (s := s) hv ht
    refine Delivers.tagged _ _ _ ?_
    exact Delivers.cursor_cut (q := child) (reader.scan_valid (t := specToken kw) hs.symm).1.1.bounds.1
      {tokens := [specToken kw]} h ext (by simp [ht])
      (ih t child (.Node .«Type») ctx rfl hm hc hv)

end seedbed_typescript.parser.driver.mapped_parameter
