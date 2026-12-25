import Proofs.TypeScript.Parser.DriverProbeGroups
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.parameter_probe

open Spec.TypeScript
open list (Head)

variable {src : reader.Input} {s t : full.Parser} {head : Head} {ctx : Initial.Context}
  {items : Initial.Items Full.Node} {post : Post}

theorem Loop.missing_spec [src.Fresh] (l : Loop src s head ctx items post)
    (ext : full.Extends s t) (ht : t.log.entries = s.log.entries)
    (eq : read src head ctx = Full.probeParameterMissing src.spec head.depth.val
      Full.driverRules ctx head.items.span.stop.val) :
    missing src t head ⦃ k u => Goal src head post k u ⦄ := by
  simp only [missing, child, Std.bind_ok]
  apply WP.spec_bind (reader.scan_doc_spec src head.items.span.stop .Normal t.mode)
  intro item hs
  simp only [specGoal, ← l.mode ext] at hs
  rw [Full.probeParameterMissing, ← hs] at eq
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact l.onError ext (by intro bad; cases bad) eq
  | Ok x =>
    have scan : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes head.items.span.stop.val .normal =
        .ok (specToken x) := hs.symm
    simp only [specScan, kind_ne, Std.bind_ok, show specTokenKind .Question = .question by rfl,
      show (specToken x).kind = specTokenKind x.kind by rfl] at eq ⊢
    by_cases test : specTokenKind x.kind = .question
    case neg =>
      simp only [ite_eq_right test, ↓reduceIte] at eq ⊢
      exact l.groups_spec ext ht scan eq
    simp only [ite_eq_left test, Bool.false_eq_true, ↓reduceIte] at eq ⊢
    step with trace.Trace.push_entries t.log x ext.2.1 as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, added⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact l.large ext hmax
    have more := full.Extends.append_log (s := t) hv added
    exact l.annotation_spec (ext.trans more) (recorded_recovery ht added) x.span.stop eq

end seedbed_typescript.parser.driver.parameter_probe
