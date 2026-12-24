import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceTypeContext
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.type_context.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_mapped_member_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_mapped_member s ⦃ i => Reports Full.ChoiceTypeContext.group (some i)
      (some (⟨"mapped_member", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_mapped_property_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_mapped_property s ⦃ i => Reports Full.ChoiceTypeContext.group (some i)
      (some (⟨"mapped_property", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_infer_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_infer s ⦃ i => Reports Full.ChoiceTypeContext.group (some i)
      (some (⟨"infer", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.type_context.marks
