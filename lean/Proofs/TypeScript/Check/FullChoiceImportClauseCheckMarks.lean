import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceImportClauseCheck
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.import_clause_check.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_type_default_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_type_default s ⦃ i => Reports Full.ChoiceImportClauseCheck.group (some i)
      (some (⟨"type_default", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_defer_default_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_defer_default s ⦃ i => Reports Full.ChoiceImportClauseCheck.group (some i)
      (some (⟨"defer_default", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_defer_named_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_defer_named s ⦃ i => Reports Full.ChoiceImportClauseCheck.group (some i)
      (some (⟨"defer_named", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_type_import_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_type_import s ⦃ i => Reports Full.ChoiceImportClauseCheck.group (some i)
      (some (⟨"type_import", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_type_export_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_type_export s ⦃ i => Reports Full.ChoiceImportClauseCheck.group (some i)
      (some (⟨"type_export", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_type_alias_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_type_alias s ⦃ i => Reports Full.ChoiceImportClauseCheck.group (some i)
      (some (⟨"type_alias", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_string_export_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_string_export s ⦃ i => Reports Full.ChoiceImportClauseCheck.group (some i)
      (some (⟨"string_export", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_declare_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_declare s ⦃ i => Reports Full.ChoiceImportClauseCheck.group (some i)
      (some (⟨"declare", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.import_clause_check.marks
