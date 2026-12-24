import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceReservedTypeName
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.reserved_type_name.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_class_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_class s ⦃ i => Reports Full.ChoiceReservedTypeName.group (some i)
      (some (⟨"class", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_enum_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_enum s ⦃ i => Reports Full.ChoiceReservedTypeName.group (some i)
      (some (⟨"enum", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_interface_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_interface s ⦃ i => Reports Full.ChoiceReservedTypeName.group (some i)
      (some (⟨"interface", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_alias_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_alias s ⦃ i => Reports Full.ChoiceReservedTypeName.group (some i)
      (some (⟨"alias", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.reserved_type_name.marks
