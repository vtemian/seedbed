import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceDynamicName
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.dynamic_name.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_enum_member_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_enum_member s ⦃ i => Reports Full.ChoiceDynamicName.group (some i)
      (some (⟨"enum_member", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_class_field_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_class_field s ⦃ i => Reports Full.ChoiceDynamicName.group (some i)
      (some (⟨"class_field", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_interface_member_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_interface_member s ⦃ i => Reports Full.ChoiceDynamicName.group (some i)
      (some (⟨"interface_member", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_type_member_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_type_member s ⦃ i => Reports Full.ChoiceDynamicName.group (some i)
      (some (⟨"type_member", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_ambient_method_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_ambient_method s ⦃ i => Reports Full.ChoiceDynamicName.group (some i)
      (some (⟨"ambient_method", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_overload_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_overload s ⦃ i => Reports Full.ChoiceDynamicName.group (some i)
      (some (⟨"overload", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.dynamic_name.marks
