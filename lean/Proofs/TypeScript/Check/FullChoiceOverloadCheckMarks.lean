import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceOverloadCheck
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.overload_check.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_visibility_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_visibility s ⦃ i => Reports Full.ChoiceOverloadCheck.group (some i)
      (some (⟨"visibility", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_optional_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_optional s ⦃ i => Reports Full.ChoiceOverloadCheck.group (some i)
      (some (⟨"optional", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_abstract_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_abstract s ⦃ i => Reports Full.ChoiceOverloadCheck.group (some i)
      (some (⟨"abstract", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_static_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_static s ⦃ i => Reports Full.ChoiceOverloadCheck.group (some i)
      (some (⟨"static", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_name_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_name s ⦃ i => Reports Full.ChoiceOverloadCheck.group (some i)
      (some (⟨"name", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_constructor_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_constructor s ⦃ i => Reports Full.ChoiceOverloadCheck.group (some i)
      (some (⟨"constructor", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_missing_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_missing s ⦃ i => Reports Full.ChoiceOverloadCheck.group (some i)
      (some (⟨"missing", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_consecutive_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_consecutive s ⦃ i => Reports Full.ChoiceOverloadCheck.group (some i)
      (some (⟨"consecutive", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_multiple_constructors_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_multiple_constructors s ⦃ i => Reports Full.ChoiceOverloadCheck.group (some i)
      (some (⟨"multiple_constructors", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_multiple_functions_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_multiple_functions s ⦃ i => Reports Full.ChoiceOverloadCheck.group (some i)
      (some (⟨"multiple_functions", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_export_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_export s ⦃ i => Reports Full.ChoiceOverloadCheck.group (some i)
      (some (⟨"export", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_ambient_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_ambient s ⦃ i => Reports Full.ChoiceOverloadCheck.group (some i)
      (some (⟨"ambient", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.overload_check.marks
