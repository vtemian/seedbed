import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceDecoratorCheck
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.decorator_check.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_placement_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_placement s ⦃ i => Reports Full.ChoiceDecoratorCheck.group (some i)
      (some (⟨"placement", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_overload_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_overload s ⦃ i => Reports Full.ChoiceDecoratorCheck.group (some i)
      (some (⟨"overload", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_export_sides_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_export_sides s ⦃ i => Reports Full.ChoiceDecoratorCheck.group (some i)
      (some (⟨"export_sides", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_expression_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_expression s ⦃ i => Reports Full.ChoiceDecoratorCheck.group (some i)
      (some (⟨"expression", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.decorator_check.marks
