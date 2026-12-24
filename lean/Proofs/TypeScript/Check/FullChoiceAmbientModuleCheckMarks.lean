import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceAmbientModuleCheck
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.ambient_module_check.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_quoted_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_quoted s ⦃ i => Reports Full.ChoiceAmbientModuleCheck.group (some i)
      (some (⟨"quoted", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_global_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_global s ⦃ i => Reports Full.ChoiceAmbientModuleCheck.group (some i)
      (some (⟨"global", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_augmentation_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_augmentation s ⦃ i => Reports Full.ChoiceAmbientModuleCheck.group (some i)
      (some (⟨"augmentation", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_relative_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_relative s ⦃ i => Reports Full.ChoiceAmbientModuleCheck.group (some i)
      (some (⟨"relative", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_nested_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_nested s ⦃ i => Reports Full.ChoiceAmbientModuleCheck.group (some i)
      (some (⟨"nested", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_exported_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_exported s ⦃ i => Reports Full.ChoiceAmbientModuleCheck.group (some i)
      (some (⟨"exported", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_pattern_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_pattern s ⦃ i => Reports Full.ChoiceAmbientModuleCheck.group (some i)
      (some (⟨"pattern", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_relative_reference_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_relative_reference s ⦃ i => Reports Full.ChoiceAmbientModuleCheck.group (some i)
      (some (⟨"relative_reference", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_augmentation_import_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_augmentation_import s ⦃ i => Reports Full.ChoiceAmbientModuleCheck.group (some i)
      (some (⟨"augmentation_import", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_augmentation_export_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_augmentation_export s ⦃ i => Reports Full.ChoiceAmbientModuleCheck.group (some i)
      (some (⟨"augmentation_export", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.ambient_module_check.marks
