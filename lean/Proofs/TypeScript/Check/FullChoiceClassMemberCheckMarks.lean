import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceClassMemberCheck
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.class_member_check.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_prototype_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_prototype s ⦃ i => Reports Full.ChoiceClassMemberCheck.group (some i)
      (some (⟨"prototype", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_accessor_abstract_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_accessor_abstract s ⦃ i => Reports Full.ChoiceClassMemberCheck.group (some i)
      (some (⟨"accessor_abstract", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_accessor_visibility_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_accessor_visibility s ⦃ i => Reports Full.ChoiceClassMemberCheck.group (some i)
      (some (⟨"accessor_visibility", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.class_member_check.marks
