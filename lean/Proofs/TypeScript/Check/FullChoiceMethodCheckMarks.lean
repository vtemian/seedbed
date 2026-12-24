import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceMethodCheck
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.method_check.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_object_modifiers_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_object_modifiers s ⦃ i => Reports Full.ChoiceMethodCheck.group (some i)
      (some (⟨"object_modifiers", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_optional_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_optional s ⦃ i => Reports Full.ChoiceMethodCheck.group (some i)
      (some (⟨"optional", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_definite_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_definite s ⦃ i => Reports Full.ChoiceMethodCheck.group (some i)
      (some (⟨"definite", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_missing_body_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_missing_body s ⦃ i => Reports Full.ChoiceMethodCheck.group (some i)
      (some (⟨"missing_body", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_abstract_body_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_abstract_body s ⦃ i => Reports Full.ChoiceMethodCheck.group (some i)
      (some (⟨"abstract_body", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_generator_name_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_generator_name s ⦃ i => Reports Full.ChoiceMethodCheck.group (some i)
      (some (⟨"generator_name", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.method_check.marks
