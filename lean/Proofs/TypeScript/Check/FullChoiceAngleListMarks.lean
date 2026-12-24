import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceAngleList
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.angle_list.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_empty_parameters_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_empty_parameters s ⦃ i => Reports Full.ChoiceAngleList.group (some i)
      (some (⟨"empty_parameters", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_empty_arguments_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_empty_arguments s ⦃ i => Reports Full.ChoiceAngleList.group (some i)
      (some (⟨"empty_arguments", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_trailing_arguments_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_trailing_arguments s ⦃ i => Reports Full.ChoiceAngleList.group (some i)
      (some (⟨"trailing_arguments", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.angle_list.marks
