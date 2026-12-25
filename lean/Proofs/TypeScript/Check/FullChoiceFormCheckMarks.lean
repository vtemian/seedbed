import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceFormCheck
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.form_check.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_import_modifier_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_import_modifier s ⦃ i => Reports Full.ChoiceFormCheck.group (some i)
      (some (⟨"import_modifier", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_assignment_modifier_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_assignment_modifier s ⦃ i => Reports Full.ChoiceFormCheck.group (some i)
      (some (⟨"assignment_modifier", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_object_accessor_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_object_accessor s ⦃ i => Reports Full.ChoiceFormCheck.group (some i)
      (some (⟨"object_accessor", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_type_accessor_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_type_accessor s ⦃ i => Reports Full.ChoiceFormCheck.group (some i)
      (some (⟨"type_accessor", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_unblocked_type_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_unblocked_type s ⦃ i => Reports Full.ChoiceFormCheck.group (some i)
      (some (⟨"unblocked_type", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_arrow_line_break_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_arrow_line_break s ⦃ i => Reports Full.ChoiceFormCheck.group (some i)
      (some (⟨"arrow_line_break", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_empty_branch_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_empty_branch s ⦃ i => Reports Full.ChoiceFormCheck.group (some i)
      (some (⟨"empty_branch", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_catch_initializer_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_catch_initializer s ⦃ i => Reports Full.ChoiceFormCheck.group (some i)
      (some (⟨"catch_initializer", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_unnamed_class_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_unnamed_class s ⦃ i => Reports Full.ChoiceFormCheck.group (some i)
      (some (⟨"unnamed_class", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_const_assertion_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_const_assertion s ⦃ i => Reports Full.ChoiceFormCheck.group (some i)
      (some (⟨"const_assertion", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_private_property_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_private_property s ⦃ i => Reports Full.ChoiceFormCheck.group (some i)
      (some (⟨"private_property", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_private_method_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_private_method s ⦃ i => Reports Full.ChoiceFormCheck.group (some i)
      (some (⟨"private_method", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.form_check.marks
