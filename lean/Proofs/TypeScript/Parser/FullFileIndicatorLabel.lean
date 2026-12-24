import Proofs.TypeScript.Parser.FullFileReadSelected
import Spec.TypeScript.Full.FileOperationRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript

def Indicator.choice : Indicator → Alternative .external_module_indicator
  | .Explicit => ⟨"explicit", by decide⟩
  | .ImportMeta => ⟨"import_meta", by decide⟩
  | .Script => ⟨"script", by decide⟩

private theorem classify_spec {src : Source} {s : Parser} {t : Table}
    {id : Option NodeId} {node : Option Full.Node}
    (seen : Scanned src s t)
    (resolved : resolveOptional (decode src s.nodes.val) id = some node) :
    classify t id ⦃ label => label.choice = Full.indicatorChoice node ⦄ := by
  cases id with
  | none =>
    rw [resolveOptional] at resolved
    cases resolved
    exact (WP.spec_ok _).mpr rfl
  | some id =>
    rw [resolveOptional] at resolved
    obtain ⟨v, hit, rfl⟩ := Option.map_eq_some_iff.mp resolved
    have direct : (lookup t id).explicit = v.explicitModule :=
      congrArg Full.FileSignal.Row.explicit (seen id v hit)
    rw [classify, get_eq, Std.bind_ok, direct]
    cases flag : v.explicitModule <;>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, Full.indicatorChoice, flag,
        Indicator.choice]

theorem from_table_spec (src : Slice U8) (selected : file_reparse.Selected)
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : selected.Valid (specSource src) kind f)
    (parsed : Full.parseFile (specSource src) kind.spec = .ok f)
    {t : Table} (seen : Scanned (specSource src) selected.state t) :
    from_table t selected ⦃ result =>
      Full.indicatorBody.run kind.spec (specSource src) = some result.1.choice ∧
      resolveOptional (decode (specSource src) selected.state.nodes.val) result.2 =
        some f.indicator ⦄ := by
  unfold from_table
  step with roots_spec seen selected.statements valid.resolved as ⟨id, resolved⟩
  step with classify_spec seen resolved as ⟨label, eq⟩
  exact ⟨(Full.indicatorBody_run parsed).trans (congrArg some eq.symm), resolved⟩

theorem parse_external_module_indicator_spec (src : Slice U8) (selected : file_reparse.Selected)
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : selected.Valid (specSource src) kind f)
    (parsed : Full.parseFile (specSource src) kind.spec = .ok f) :
    parse_external_module_indicator src selected ⦃ result =>
      Full.indicatorBody.run kind.spec (specSource src) = some result.1.choice ∧
      resolveOptional (decode (specSource src) selected.state.nodes.val) result.2 =
        some f.indicator ⦄ := by
  unfold parse_external_module_indicator
  step with scan_spec inspect_spec inspect_total src selected.state as ⟨t, seen⟩
  exact from_table_spec src selected valid parsed seen

end seedbed_typescript.parser.full.file_module
