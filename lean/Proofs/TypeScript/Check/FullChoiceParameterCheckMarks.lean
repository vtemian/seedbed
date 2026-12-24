import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceParameterCheck
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.parameter_check.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_rest_last_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_rest_last s ⦃ i => Reports Full.ChoiceParameterCheck.group (some i)
      (some (⟨"rest_last", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_rest_comma_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_rest_comma s ⦃ i => Reports Full.ChoiceParameterCheck.group (some i)
      (some (⟨"rest_comma", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_rest_optional_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_rest_optional s ⦃ i => Reports Full.ChoiceParameterCheck.group (some i)
      (some (⟨"rest_optional", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_rest_initializer_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_rest_initializer s ⦃ i => Reports Full.ChoiceParameterCheck.group (some i)
      (some (⟨"rest_initializer", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_optional_initializer_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_optional_initializer s ⦃ i => Reports Full.ChoiceParameterCheck.group (some i)
      (some (⟨"optional_initializer", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_required_after_optional_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_required_after_optional s ⦃ i => Reports Full.ChoiceParameterCheck.group (some i)
      (some (⟨"required_after_optional", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_binding_optional_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_binding_optional s ⦃ i => Reports Full.ChoiceParameterCheck.group (some i)
      (some (⟨"binding_optional", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_bodyless_default_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_bodyless_default s ⦃ i => Reports Full.ChoiceParameterCheck.group (some i)
      (some (⟨"bodyless_default", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.parameter_check.marks
