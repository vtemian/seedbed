import Spec.TypeScript.Full.HintDot

namespace Spec.TypeScript.Full

open Initial

theorem completedHintProbe {src : Source} {pos d : Nat} {ctx : Context}
    (bound : pos ≤ src.length) {answer : Reply Delimited}
    (read : run grammar src d .type_arguments (ctx.enter .typeProbe) pos = answer)
    (enough : answer ≠ .fail .exhausted) :
    run grammar src (ranks.fuel src) .type_arguments (ctx.enter .typeProbe) pos = answer := by
  have settled := Ranks.run_outcome (r := .type_arguments) (ctx := ctx.enter .typeProbe)
    grammar_checked rfl bound d
  exact (settled.resolve_left (by rw [read]; exact enough)).symm.trans read

theorem FirstElement.context_eq {src : Source} {kind : FileKind} (e : FirstElement src kind) :
    (if e.diagnostic.isSome then FilePass.reparse else .first) = e.item.pass := by
  cases h : e.diagnostic with
  | none => exact (e.original h).symm
  | some why => exact (e.retry why h).1.symm

end Spec.TypeScript.Full
