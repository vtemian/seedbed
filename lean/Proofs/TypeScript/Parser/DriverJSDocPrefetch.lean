import Proofs.TypeScript.Parser.DriverJSDocOptional
import Proofs.TypeScript.Parser.DriverYieldLex
import Spec.TypeScript.Full.JSDocItemRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsdoc_parameters

open Spec.TypeScript

def PrefetchRel (value : Full.Node) (_ : full.Parser) (q : Usize) (v : Full.Node)
    (stop : Nat) : Prop := v = value ∧ stop = q.val

theorem prefetch_spec (src : reader.Input) (s : full.Parser) (context : full.Context)
    (item : cursor.Read) (ctx : Initial.Context) {x : dispatch.Value} {value : Full.Node}
    {pos : Nat} (hm : ctx.mode = specMode s.mode) (hc : context = full.project ctx)
    (h : s.log.Valid) (arg : dispatch.DocParameterValue src.spec pos s x value item.stop.val)
    (hi : pos ≤ item.stop.val) (unpack : cursor.unpack x = ok (some item)) :
    prefetch src s context item ⦃ r out => full.Post (PrefetchRel value) s r out
      (Full.jsdocPrefetch src.spec (ctx.enter .type) value item.stop.val) ⦄ := by
  obtain ⟨_, eq, rfl⟩ := file.result_of_spec (ends_optional_spec arg hi unpack)
  have allow : context.in_jsdoc = ctx.flags.inJSDoc := by rw [hc]; rfl
  simp only [prefetch, allow, eq, Full.jsdocPrefetch,
    show (ctx.enter .type).flags.inJSDoc = ctx.flags.inJSDoc by rfl,
    show (ctx.enter .type).mode = ctx.mode by rfl]
  cases ctx.flags.inJSDoc <;> cases value.endsWithOptionalType <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
  all_goals try
    rw [WP.spec_ok]
    exact ⟨.refl h, _, _, _, rfl, ⟨rfl, rfl⟩, by simp⟩
  apply WP.spec_bind (reader.scan_doc_spec src item.stop .Normal s.mode)
  intro scanned hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases scanned with
  | Err =>
    erw [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  | Ok next =>
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      yield_expression.preceding_line_break_eq,
      show (specToken next).kind = specTokenKind next.kind by rfl,
      show specTokenKind .Star = .star by rfl]
    by_cases star : specTokenKind next.kind = .star
    case neg =>
      simp only [star, Bool.false_eq_true, ↓reduceIte, false_and, Std.bind_ok, WP.spec_ok]
      exact ⟨.refl h, _, _, _, rfl, ⟨rfl, rfl⟩, by simp⟩
    simp only [star, true_and, ↓reduceIte, Std.bind_ok]
    cases (specToken next).precedingLineBreak with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨.refl h, _, _, _, rfl, ⟨rfl, rfl⟩, by simp⟩
    | true =>
      simp only [↓reduceIte]
      step with trace.Trace.trace_push_spec s.log next h as ⟨r, log, hp⟩
      rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
      refine ⟨full.Extends.append_log hv ht, _, _, _, rfl, ⟨rfl, rfl⟩, ?_⟩
      simp [ht]

end seedbed_typescript.parser.driver.jsdoc_parameters
