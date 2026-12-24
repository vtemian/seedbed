import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceObjectCheck
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.object_check.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_duplicate_data_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_duplicate_data s ⦃ i => Reports Full.ChoiceObjectCheck.group (some i)
      (some (⟨"duplicate_data", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_duplicate_method_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_duplicate_method s ⦃ i => Reports Full.ChoiceObjectCheck.group (some i)
      (some (⟨"duplicate_method", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_duplicate_accessor_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_duplicate_accessor s ⦃ i => Reports Full.ChoiceObjectCheck.group (some i)
      (some (⟨"duplicate_accessor", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_conflict_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_conflict s ⦃ i => Reports Full.ChoiceObjectCheck.group (some i)
      (some (⟨"conflict", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.object_check.marks
