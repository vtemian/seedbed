import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceAmbientCheck
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.ambient_check.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_declare_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_declare s ⦃ i => Reports Full.ChoiceAmbientCheck.group (some i)
      (some (⟨"declare", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_implementation_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_implementation s ⦃ i => Reports Full.ChoiceAmbientCheck.group (some i)
      (some (⟨"implementation", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_statement_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_statement s ⦃ i => Reports Full.ChoiceAmbientCheck.group (some i)
      (some (⟨"statement", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_initializer_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_initializer s ⦃ i => Reports Full.ChoiceAmbientCheck.group (some i)
      (some (⟨"initializer", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_constant_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_constant s ⦃ i => Reports Full.ChoiceAmbientCheck.group (some i)
      (some (⟨"constant", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_redundant_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_redundant s ⦃ i => Reports Full.ChoiceAmbientCheck.group (some i)
      (some (⟨"redundant", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_assignment_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_assignment s ⦃ i => Reports Full.ChoiceAmbientCheck.group (some i)
      (some (⟨"assignment", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.ambient_check.marks
