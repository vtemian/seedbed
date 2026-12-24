import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceNamespaceCheck
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.namespace_check.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_external_import_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_external_import s ⦃ i => Reports Full.ChoiceNamespaceCheck.group (some i)
      (some (⟨"external_import", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_reexport_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_reexport s ⦃ i => Reports Full.ChoiceNamespaceCheck.group (some i)
      (some (⟨"reexport", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_local_export_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_local_export s ⦃ i => Reports Full.ChoiceNamespaceCheck.group (some i)
      (some (⟨"local_export", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_assignment_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_assignment s ⦃ i => Reports Full.ChoiceNamespaceCheck.group (some i)
      (some (⟨"assignment", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_default_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_default s ⦃ i => Reports Full.ChoiceNamespaceCheck.group (some i)
      (some (⟨"default", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_nested_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_nested s ⦃ i => Reports Full.ChoiceNamespaceCheck.group (some i)
      (some (⟨"nested", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_script_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_script s ⦃ i => Reports Full.ChoiceNamespaceCheck.group (some i)
      (some (⟨"script", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_declaration_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_declaration s ⦃ i => Reports Full.ChoiceNamespaceCheck.group (some i)
      (some (⟨"declaration", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.namespace_check.marks
