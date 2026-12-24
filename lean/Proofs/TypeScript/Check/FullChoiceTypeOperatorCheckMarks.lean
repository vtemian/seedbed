import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceTypeOperatorCheck
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.type_operator_check.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_readonly_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_readonly s ⦃ i => Reports Full.ChoiceTypeOperatorCheck.group (some i)
      (some (⟨"readonly", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_symbol_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_symbol s ⦃ i => Reports Full.ChoiceTypeOperatorCheck.group (some i)
      (some (⟨"symbol", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_binding_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_binding s ⦃ i => Reports Full.ChoiceTypeOperatorCheck.group (some i)
      (some (⟨"binding", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_variable_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_variable s ⦃ i => Reports Full.ChoiceTypeOperatorCheck.group (some i)
      (some (⟨"variable", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_constant_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_constant s ⦃ i => Reports Full.ChoiceTypeOperatorCheck.group (some i)
      (some (⟨"constant", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_class_property_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_class_property s ⦃ i => Reports Full.ChoiceTypeOperatorCheck.group (some i)
      (some (⟨"class_property", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_property_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_property s ⦃ i => Reports Full.ChoiceTypeOperatorCheck.group (some i)
      (some (⟨"property", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_placement_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_placement s ⦃ i => Reports Full.ChoiceTypeOperatorCheck.group (some i)
      (some (⟨"placement", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.type_operator_check.marks
