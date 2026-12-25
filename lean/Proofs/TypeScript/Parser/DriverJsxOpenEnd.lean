import Proofs.TypeScript.Parser.DriverJsxCommon
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsx_open

open Spec.TypeScript

def EndRel (src : Source) (pos : Nat) (_ : full.Parser) (pair : Bool × Usize)
    (value : Bool × Token) (stop : Nat) : Prop :=
  value.1 = pair.1 ∧ value.2.span.stop = pair.2.val ∧ stop = pair.2.val ∧
    pos ≤ pair.2.val ∧ pair.2.val ≤ src.length

theorem end_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (pos : Usize) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (h : s.log.Valid) :
    «end» src s pos ⦃ r out => full.Post (EndRel src.spec pos.val) s r out
      (Full.jsxOpenEnd src.spec ctx pos.val) ⦄ := by
  unfold «end» Full.jsxOpenEnd
  apply WP.spec_bind (reader.scan_doc_spec src pos .JsxTag s.mode)
  intro r hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases r with
  | Err => erw [WP.spec_ok]; exact ⟨.refl h, rfl⟩
  | Ok x =>
    simp only [kind_eq, Std.bind_ok, specScan, show specTokenKind .Greater = .greater by rfl,
      show (specToken x).kind = specTokenKind x.kind by rfl, decide_eq_true_eq]
    by_cases gt : specTokenKind x.kind = .greater
    · simp only [ite_eq_left gt]
      step with trace.Trace.push_entries s.log x h as ⟨r, log, hp⟩
      rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
      have bounds := (reader.scan_valid (t := specToken x) hs.symm).1.1.bounds
      exact ⟨full.Extends.append_log hv ht, _, _, _, rfl, ⟨rfl, rfl, rfl, bounds⟩, by simp [ht]⟩
    simp only [ite_eq_right gt]
    apply WP.spec_bind (import_token.take_spec src s pos .Slash .Required ctx hm h trivial)
    rintro ⟨r, t⟩ ⟨ext, result⟩
    simp only [import_token.Mode.read, show specTokenKind .Slash = .slash by rfl] at result
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      refine ⟨ext, ?_⟩
      cases e
      case Miss => exact False.elim (Full.import_required_noMiss result.2)
      case TooLarge => exact result
      all_goals rw [result]; rfl
    | Ok sp =>
      obtain ⟨_, _, tr, hit, ⟨_, rfl, _, le, _⟩, seen⟩ := result
      simp only [core.result.Result.Insts.CoreOpsTry.branch, hit, Full.import_bind_hit,
        Full.jsxTagRight]
      obtain ⟨y, eq, sy⟩ := file.result_of_spec (reader.scan_doc_spec src sp.stop .JsxTag t.mode)
      simp [eq]
      simp only [specGoal, ext.1, ← hm] at sy
      rw [← sy]
      cases y with
      | Err => erw [WP.spec_ok]; exact ⟨ext, rfl⟩
      | Ok right =>
        simp only [kind_ne, Std.bind_ok, specScan, show specTokenKind .Greater = .greater by rfl,
          show (specToken right).kind = specTokenKind right.kind by rfl]
        by_cases last : specTokenKind right.kind = .greater
        case neg => simp [last]; exact ⟨ext, rfl⟩
        simp only [ite_eq_left last, Bool.false_eq_true, ↓reduceIte]
        step with trace.Trace.push_entries t.log right ext.2.1 as ⟨r, log, hp⟩
        rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
        · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          exact ⟨ext, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from ext.2.1))⟩
        simp only [Std.bind_ok, WP.spec_ok]
        have bounds := (reader.scan_valid (t := specToken right) sy.symm).1.1.bounds
        refine ⟨ext.trans (.append_log hv ht), _, _, _, rfl, ⟨rfl, rfl, rfl, le.trans bounds.1,
          bounds.2⟩, ?_⟩
        have tail := Initial.Derivation.observed_append tr ⟨[specToken right], []⟩
        simp [Initial.Derivation.append] at tail
        simp [ht, seen, Initial.Derivation.append, tail]

end seedbed_typescript.parser.driver.jsx_open
