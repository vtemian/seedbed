import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.CheckChoiceClassPrivate
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.class_private.marks

open Spec.TypeScript parser.full.check_stack

theorem emit_static_instance_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_static_instance s ⦃ i => Reports Full.ChoiceClassPrivate.group (some i)
      (some (⟨"static_instance", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

theorem emit_duplicate_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_duplicate s ⦃ i => Reports Full.ChoiceClassPrivate.group (some i)
      (some (⟨"duplicate", by decide⟩, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)

end seedbed_typescript.check.class_private.marks
