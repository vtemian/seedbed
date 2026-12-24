import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceParameterProperty
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.parameter_property.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_owner_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_owner s ⦃ i => Reports Full.ChoiceParameterProperty.group (some i)
      (some (⟨"owner", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_name_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_name s ⦃ i => Reports Full.ChoiceParameterProperty.group (some i)
      (some (⟨"name", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_pattern_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_pattern s ⦃ i => Reports Full.ChoiceParameterProperty.group (some i)
      (some (⟨"pattern", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_rest_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_rest s ⦃ i => Reports Full.ChoiceParameterProperty.group (some i)
      (some (⟨"rest", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.parameter_property.marks
