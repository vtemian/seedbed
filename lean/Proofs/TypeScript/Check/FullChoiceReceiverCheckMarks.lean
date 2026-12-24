import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceReceiverCheck
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.receiver_check.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_placement_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_placement s ⦃ i => Reports Full.ChoiceReceiverCheck.group (some i)
      (some (⟨"placement", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_constructor_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_constructor s ⦃ i => Reports Full.ChoiceReceiverCheck.group (some i)
      (some (⟨"constructor", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_arrow_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_arrow s ⦃ i => Reports Full.ChoiceReceiverCheck.group (some i)
      (some (⟨"arrow", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_accessor_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_accessor s ⦃ i => Reports Full.ChoiceReceiverCheck.group (some i)
      (some (⟨"accessor", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.receiver_check.marks
