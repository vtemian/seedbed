import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceModifierCheck
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.modifier_check.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_illegal_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_illegal s ⦃ i => Reports Full.ChoiceModifierCheck.group (some i)
      (some (⟨"illegal", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_duplicate_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_duplicate s ⦃ i => Reports Full.ChoiceModifierCheck.group (some i)
      (some (⟨"duplicate", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_visibility_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_visibility s ⦃ i => Reports Full.ChoiceModifierCheck.group (some i)
      (some (⟨"visibility", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_order_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_order s ⦃ i => Reports Full.ChoiceModifierCheck.group (some i)
      (some (⟨"order", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_conflict_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_conflict s ⦃ i => Reports Full.ChoiceModifierCheck.group (some i)
      (some (⟨"conflict", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_namespace_default_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_namespace_default s ⦃ i => Reports Full.ChoiceModifierCheck.group (some i)
      (some (⟨"namespace_default", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_abstract_owner_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_abstract_owner s ⦃ i => Reports Full.ChoiceModifierCheck.group (some i)
      (some (⟨"abstract_owner", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_private_visibility_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_private_visibility s ⦃ i => Reports Full.ChoiceModifierCheck.group (some i)
      (some (⟨"private_visibility", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_private_modifier_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_private_modifier s ⦃ i => Reports Full.ChoiceModifierCheck.group (some i)
      (some (⟨"private_modifier", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_async_owner_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_async_owner s ⦃ i => Reports Full.ChoiceModifierCheck.group (some i)
      (some (⟨"async_owner", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_async_ambient_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_async_ambient s ⦃ i => Reports Full.ChoiceModifierCheck.group (some i)
      (some (⟨"async_ambient", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_constructor_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_constructor s ⦃ i => Reports Full.ChoiceModifierCheck.group (some i)
      (some (⟨"constructor", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_parameter_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_parameter s ⦃ i => Reports Full.ChoiceModifierCheck.group (some i)
      (some (⟨"parameter", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.modifier_check.marks
