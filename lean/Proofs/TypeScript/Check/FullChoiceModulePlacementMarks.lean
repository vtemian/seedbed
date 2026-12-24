import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceModulePlacement
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.module_placement.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_import_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_import s ⦃ i => Reports Full.ChoiceModulePlacement.group (some i)
      (some (⟨"import", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_export_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_export s ⦃ i => Reports Full.ChoiceModulePlacement.group (some i)
      (some (⟨"export", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_assignment_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_assignment s ⦃ i => Reports Full.ChoiceModulePlacement.group (some i)
      (some (⟨"assignment", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_default_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_default s ⦃ i => Reports Full.ChoiceModulePlacement.group (some i)
      (some (⟨"default", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_namespace_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_namespace s ⦃ i => Reports Full.ChoiceModulePlacement.group (some i)
      (some (⟨"namespace", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_module_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_module s ⦃ i => Reports Full.ChoiceModulePlacement.group (some i)
      (some (⟨"module", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_keyword_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_keyword s ⦃ i => Reports Full.ChoiceModulePlacement.group (some i)
      (some (⟨"keyword", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.module_placement.marks
