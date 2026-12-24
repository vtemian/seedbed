import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceAttributeCheck
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.attribute_check.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_string_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_string s ⦃ i => Reports Full.ChoiceAttributeCheck.group (some i)
      (some (⟨"string", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_count_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_count s ⦃ i => Reports Full.ChoiceAttributeCheck.group (some i)
      (some (⟨"count", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_key_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_key s ⦃ i => Reports Full.ChoiceAttributeCheck.group (some i)
      (some (⟨"key", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_mode_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_mode s ⦃ i => Reports Full.ChoiceAttributeCheck.group (some i)
      (some (⟨"mode", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_type_only_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_type_only s ⦃ i => Reports Full.ChoiceAttributeCheck.group (some i)
      (some (⟨"type_only", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_value_only_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_value_only s ⦃ i => Reports Full.ChoiceAttributeCheck.group (some i)
      (some (⟨"value_only", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_obsolete_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_obsolete s ⦃ i => Reports Full.ChoiceAttributeCheck.group (some i)
      (some (⟨"obsolete", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.attribute_check.marks
