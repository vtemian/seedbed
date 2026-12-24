import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceGeneratorCheck
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.generator_check.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_ambient_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_ambient s ⦃ i => Reports Full.ChoiceGeneratorCheck.group (some i)
      (some (⟨"ambient", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_missing_body_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_missing_body s ⦃ i => Reports Full.ChoiceGeneratorCheck.group (some i)
      (some (⟨"missing_body", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.generator_check.marks
