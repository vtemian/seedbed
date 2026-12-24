import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoicePredicateCheck
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.predicate_check.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_placement_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_placement s ⦃ i => Reports Full.ChoicePredicateCheck.group (some i)
      (some (⟨"placement", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_rest_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_rest s ⦃ i => Reports Full.ChoicePredicateCheck.group (some i)
      (some (⟨"rest", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_binding_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_binding s ⦃ i => Reports Full.ChoicePredicateCheck.group (some i)
      (some (⟨"binding", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_missing_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_missing s ⦃ i => Reports Full.ChoicePredicateCheck.group (some i)
      (some (⟨"missing", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.predicate_check.marks
