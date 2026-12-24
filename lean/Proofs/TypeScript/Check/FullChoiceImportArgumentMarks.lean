import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceImportArgument
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.import_argument.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_module_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_module s ⦃ i => Reports Full.ChoiceImportArgument.group (some i)
      (some (⟨"module", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_type_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_type s ⦃ i => Reports Full.ChoiceImportArgument.group (some i)
      (some (⟨"type", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_call_type_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_call_type s ⦃ i => Reports Full.ChoiceImportArgument.group (some i)
      (some (⟨"call_type", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_arity_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_arity s ⦃ i => Reports Full.ChoiceImportArgument.group (some i)
      (some (⟨"arity", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_spread_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_spread s ⦃ i => Reports Full.ChoiceImportArgument.group (some i)
      (some (⟨"spread", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.import_argument.marks
