import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceMemberModifier
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.member_modifier.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_constant_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_constant s ⦃ i => Reports Full.ChoiceMemberModifier.group (some i)
      (some (⟨"constant", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_readonly_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_readonly s ⦃ i => Reports Full.ChoiceMemberModifier.group (some i)
      (some (⟨"readonly", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_accessor_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_accessor s ⦃ i => Reports Full.ChoiceMemberModifier.group (some i)
      (some (⟨"accessor", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_abstract_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_abstract s ⦃ i => Reports Full.ChoiceMemberModifier.group (some i)
      (some (⟨"abstract", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_type_member_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_type_member s ⦃ i => Reports Full.ChoiceMemberModifier.group (some i)
      (some (⟨"type_member", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_class_member_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_class_member s ⦃ i => Reports Full.ChoiceMemberModifier.group (some i)
      (some (⟨"class_member", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_module_member_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_module_member s ⦃ i => Reports Full.ChoiceMemberModifier.group (some i)
      (some (⟨"module_member", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.member_modifier.marks
