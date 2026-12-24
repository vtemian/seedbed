import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Cost
import Spec.TypeScript.Full.Rules.TypeProbe

namespace Spec.TypeScript.Full

open Initial

variable {r : Rule} {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {args : Delimited} {tr : Derivation}

theorem typeArgumentDiagnostic_result {src : Read.Input} :
    Doc.eval src.entry src.bytes call ctx pos (typeArgumentDiagnostic (r := r)) =
      .fail (if ctx.flags.typeProbe then .miss else
        match call .type_arguments_in_expression (ctx.enter .typeProbe) pos with
        | .fail reason => reason.speculate
        | .hit .. =>
          match call .type_arguments ctx pos with
          | .fail reason => reason
          | .hit .. => .miss) := by
  cases hp : ctx.flags.typeProbe with
  | true => simp [typeArgumentDiagnostic, Doc.eval, hp]
  | false =>
    cases hl : call .type_arguments_in_expression (ctx.enter .typeProbe) pos with
    | fail => simp [typeArgumentDiagnostic, Doc.eval, hp, hl]
    | hit =>
      cases ht : call .type_arguments ctx pos <;> simp [typeArgumentDiagnostic, Doc.eval, hp, hl, ht]

theorem expressionArguments_hit {src : Read.Input} :
    Doc.eval src.entry src.bytes call ctx pos (expressionArguments (r := r)) = .hit args stop tr ↔
      call .type_arguments_in_expression ctx pos = .hit args stop tr := by
  rw [expressionArguments, Doc.eval_choice, Doc.eval_ref, typeArgumentDiagnostic_result]
  cases call .type_arguments_in_expression ctx pos with
  | fail reason => cases reason <;> simp [choiceReply]
  | hit => rfl

theorem expressionArguments_diagnostic {src : Read.Input} {p : Nat}
    (strict : ctx.flags.typeProbe = false)
    (miss : call .type_arguments_in_expression ctx pos = .fail .miss)
    (probe : call .type_arguments_in_expression (ctx.enter .typeProbe) pos = .hit args stop tr)
    (error : call .type_arguments ctx pos = .fail (.syntaxError p)) :
    Doc.eval src.entry src.bytes call ctx pos (expressionArguments (r := r)) = .fail (.syntaxError p) := by
  rw [expressionArguments, Doc.eval_choice, Doc.eval_ref, miss, typeArgumentDiagnostic_result]
  simp [choiceReply, strict, probe, error]

theorem expressionArguments_miss {src : Read.Input} {reason : Failure}
    (miss : call .type_arguments_in_expression ctx pos = .fail .miss)
    (probe : call .type_arguments_in_expression (ctx.enter .typeProbe) pos = .fail reason)
    (ordinary : reason.speculate = .miss) :
    Doc.eval src.entry src.bytes call ctx pos (expressionArguments (r := r)) = .fail .miss := by
  rw [expressionArguments, Doc.eval_choice, Doc.eval_ref, miss, typeArgumentDiagnostic_result]
  simp [choiceReply, probe, ordinary]

theorem expressionArguments_typeProbe {src : Read.Input} (probe : ctx.flags.typeProbe = true) :
    Doc.eval src.entry src.bytes call ctx pos (expressionArguments (r := r)) =
      call .type_arguments_in_expression ctx pos := by
  rw [expressionArguments, Doc.eval_choice, Doc.eval_ref, typeArgumentDiagnostic_result]
  cases call .type_arguments_in_expression ctx pos with
  | fail reason => cases reason <;> simp [choiceReply, probe]
  | hit => rfl

theorem expressionArguments_typeProbe_requests (charge : Cost.Charge)
    (probe : ctx.flags.typeProbe = true) :
    Cost.requests src call charge ctx pos (expressionArguments (r := r)) =
      charge .type_arguments_in_expression ctx pos := by
  rw [expressionArguments, Cost.requests, Cost.requests, eval_ref]
  split
  · simp [typeArgumentDiagnostic, Cost.requests, eval, probe]
  · rfl

end Spec.TypeScript.Full
