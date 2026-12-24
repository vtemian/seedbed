import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceHeritageCheck
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.heritage_check.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_repeat_extends_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_repeat_extends s ⦃ i => Reports Full.ChoiceHeritageCheck.group (some i)
      (some (⟨"repeat_extends", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_late_extends_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_late_extends s ⦃ i => Reports Full.ChoiceHeritageCheck.group (some i)
      (some (⟨"late_extends", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_repeat_implements_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_repeat_implements s ⦃ i => Reports Full.ChoiceHeritageCheck.group (some i)
      (some (⟨"repeat_implements", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_interface_implements_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_interface_implements s ⦃ i => Reports Full.ChoiceHeritageCheck.group (some i)
      (some (⟨"interface_implements", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_multiple_bases_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_multiple_bases s ⦃ i => Reports Full.ChoiceHeritageCheck.group (some i)
      (some (⟨"multiple_bases", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_empty_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_empty s ⦃ i => Reports Full.ChoiceHeritageCheck.group (some i)
      (some (⟨"empty", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_trailing_comma_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_trailing_comma s ⦃ i => Reports Full.ChoiceHeritageCheck.group (some i)
      (some (⟨"trailing_comma", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_implements_name_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_implements_name s ⦃ i => Reports Full.ChoiceHeritageCheck.group (some i)
      (some (⟨"implements_name", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_extends_name_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_extends_name s ⦃ i => Reports Full.ChoiceHeritageCheck.group (some i)
      (some (⟨"extends_name", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_invalid_import_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_invalid_import s ⦃ i => Reports Full.ChoiceHeritageCheck.group (some i)
      (some (⟨"invalid_import", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.heritage_check.marks
