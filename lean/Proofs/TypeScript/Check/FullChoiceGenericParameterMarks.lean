import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceGenericParameter
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.generic_parameter.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_required_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_required s ⦃ i => Reports Full.ChoiceGenericParameter.group (some i)
      (some (⟨"required", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_constraint_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_constraint s ⦃ i => Reports Full.ChoiceGenericParameter.group (some i)
      (some (⟨"constraint", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_reserved_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_reserved s ⦃ i => Reports Full.ChoiceGenericParameter.group (some i)
      (some (⟨"reserved", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_duplicate_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_duplicate s ⦃ i => Reports Full.ChoiceGenericParameter.group (some i)
      (some (⟨"duplicate", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_modifier_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_modifier s ⦃ i => Reports Full.ChoiceGenericParameter.group (some i)
      (some (⟨"modifier", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_variance_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_variance s ⦃ i => Reports Full.ChoiceGenericParameter.group (some i)
      (some (⟨"variance", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_constant_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_constant s ⦃ i => Reports Full.ChoiceGenericParameter.group (some i)
      (some (⟨"constant", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_repeated_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_repeated s ⦃ i => Reports Full.ChoiceGenericParameter.group (some i)
      (some (⟨"repeated", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_order_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_order s ⦃ i => Reports Full.ChoiceGenericParameter.group (some i)
      (some (⟨"order", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.generic_parameter.marks
