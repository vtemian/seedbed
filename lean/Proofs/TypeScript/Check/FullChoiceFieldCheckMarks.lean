import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceFieldCheck
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.field_check.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_constructor_name_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_constructor_name s ⦃ i => Reports Full.ChoiceFieldCheck.group (some i)
      (some (⟨"constructor_name", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_optional_accessor_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_optional_accessor s ⦃ i => Reports Full.ChoiceFieldCheck.group (some i)
      (some (⟨"optional_accessor", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_interface_initializer_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_interface_initializer s ⦃ i => Reports Full.ChoiceFieldCheck.group (some i)
      (some (⟨"interface_initializer", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_type_initializer_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_type_initializer s ⦃ i => Reports Full.ChoiceFieldCheck.group (some i)
      (some (⟨"type_initializer", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_definite_initializer_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_definite_initializer s ⦃ i => Reports Full.ChoiceFieldCheck.group (some i)
      (some (⟨"definite_initializer", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_definite_type_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_definite_type s ⦃ i => Reports Full.ChoiceFieldCheck.group (some i)
      (some (⟨"definite_type", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_definite_context_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_definite_context s ⦃ i => Reports Full.ChoiceFieldCheck.group (some i)
      (some (⟨"definite_context", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.field_check.marks
