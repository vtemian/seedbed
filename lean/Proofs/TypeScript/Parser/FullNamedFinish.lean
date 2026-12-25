import Proofs.TypeScript.Parser.FullItems
import Proofs.TypeScript.Parser.FullNamedEntry
import Spec.TypeScript.Full.ReadNamedListRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.named_list

open Spec.TypeScript

theorem finish_list_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (ctx : Initial.Context)
    (importing : Bool) (start : Usize) (items : full.Items) {v : Initial.Items Full.Node}
    (hm : ctx.mode = specMode s.mode) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (rel : full.ItemsRel (specSource src.src) s items v items.span.stop.val)
    (lo : start.val ≤ items.span.stop.val) :
    finish_list src s (full.project ctx) importing (start, items) ⦃ r out =>
      full.NodePost (specSource src.src) s r out
        (Full.Read.namedFinish src.spec ctx importing start.val v) ⦄ := by
  have stop : v.span.stop = items.span.stop.val := congrArg Span.stop rel.span
  unfold finish_list Full.Read.namedFinish
  apply WP.spec_bind (reader.scan_spec src items.span.stop .Normal s.mode)
  intro item hi
  simp only [specGoal, Full.Read.scan] at hi
  rw [hm, stop, ← hi]
  cases item with
  | Err e =>
    rw [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  | Ok right =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken right).kind = specTokenKind right.kind by rfl,
      show specTokenKind .RightBrace = .rightBrace by rfl]
    by_cases hr : specTokenKind right.kind = .rightBrace
    case neg =>
      simp only [ite_eq_right hr, ↓reduceIte, WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    simp only [ite_eq_left hr, Bool.false_eq_true, ↓reduceIte]
    step with trace.Trace.push_entries s.log right h as ⟨r, log, hl⟩
    rcases hl with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    have grow := full.Extends.append_log (s := s) hv ht
    have bounds := (Full.Read.scan_valid (src := src.spec) (mode := specMode s.mode)
      (goal := .normal) (pos := items.span.stop.val) (t := specToken right) hi.symm).1.1.bounds
    have span : start.val ≤ right.span.stop.val ∧ right.span.stop.val ≤ (specSource src.src).length :=
      ⟨Nat.le_trans lo bounds.1, bounds.2⟩
    cases importing <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
      Bool.false_eq_true, ↓reduceIte]
    all_goals
      refine full.push_node_spec grow h32 ?_ rfl ?_
      · rw [full.decodeNode, ite_eq_left span]
        simp only [rel.2]
        rfl
      · simp [ht]

end seedbed_typescript.parser.named_list
