import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceAccessorCheck
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.accessor_check.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_type_parameters_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_type_parameters s ⦃ i => Reports Full.ChoiceAccessorCheck.group (some i)
      (some (⟨"type_parameters", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_getter_arity_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_getter_arity s ⦃ i => Reports Full.ChoiceAccessorCheck.group (some i)
      (some (⟨"getter_arity", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_setter_arity_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_setter_arity s ⦃ i => Reports Full.ChoiceAccessorCheck.group (some i)
      (some (⟨"setter_arity", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_setter_return_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_setter_return s ⦃ i => Reports Full.ChoiceAccessorCheck.group (some i)
      (some (⟨"setter_return", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_setter_rest_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_setter_rest s ⦃ i => Reports Full.ChoiceAccessorCheck.group (some i)
      (some (⟨"setter_rest", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_setter_optional_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_setter_optional s ⦃ i => Reports Full.ChoiceAccessorCheck.group (some i)
      (some (⟨"setter_optional", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_setter_default_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_setter_default s ⦃ i => Reports Full.ChoiceAccessorCheck.group (some i)
      (some (⟨"setter_default", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_missing_body_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_missing_body s ⦃ i => Reports Full.ChoiceAccessorCheck.group (some i)
      (some (⟨"missing_body", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_abstract_body_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_abstract_body s ⦃ i => Reports Full.ChoiceAccessorCheck.group (some i)
      (some (⟨"abstract_body", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_constructor_name_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_constructor_name s ⦃ i => Reports Full.ChoiceAccessorCheck.group (some i)
      (some (⟨"constructor_name", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.accessor_check.marks
