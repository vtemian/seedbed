import Spec.TypeScript.Full.TypeFollowEval
import Spec.TypeScript.Full.TypeListEval
import Spec.TypeScript.Full.TypeRollback

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {args : Delimited}

def typeProbeReply (src : Source) (ctx : Context) : Reply Delimited → Reply Delimited
  | .fail reason => .fail reason.speculate
  | .hit value next first =>
    match scan src next .normal ctx.mode with
    | .error _ => .fail .miss
    | .ok t =>
      match typeFollowLabel src ctx t with
      | none => .fail .miss
      | some label => .hit value next
          { first with marks := first.marks ++ [⟨.type_arguments_in_expression, label, next, next⟩] }

theorem typeArgumentsInExpression_result :
    eval src call ctx pos typeArgumentsInExpression =
      typeProbeReply src ctx (eval src call ctx pos expressionTypeList) := by
  rw [typeArgumentsInExpression, eval, eval, eval]
  cases eval src call ctx pos expressionTypeList with
  | fail => rfl
  | hit value next first =>
    rw [typeProbeReply]
    dsimp only
    cases hs : scan src next .normal ctx.mode with
    | error => rw [canFollowTypeArguments_error hs]; rfl
    | ok t =>
      rw [canFollowTypeArguments_result hs]
      cases hf : typeFollowLabel src ctx t <;> simp [hf, Derivation.append, Failure.speculate]

theorem typeArgumentsInExpression_hit :
    eval src call ctx pos typeArgumentsInExpression = .hit args stop tr ↔
      ∃ first t label, eval src call ctx pos expressionTypeList = .hit args stop first ∧
        scan src stop .normal ctx.mode = .ok t ∧ typeFollowLabel src ctx t = some label ∧
        tr = { first with marks := first.marks ++
          [⟨.type_arguments_in_expression, label, stop, stop⟩] } := by
  rw [typeArgumentsInExpression_result]
  constructor
  · intro hit
    unfold typeProbeReply at hit
    split at hit
    · contradiction
    next value next first hl =>
      split at hit
      · contradiction
      next t hs =>
        split at hit
        · contradiction
        next label hf =>
          cases hit
          exact ⟨first, t, label, hl, hs, hf, rfl⟩
  · rintro ⟨first, t, label, hl, hs, hf, rfl⟩
    simp [hl, typeProbeReply, hs, hf]

theorem typeArgumentsInExpression_veto {t : Token}
    (list : eval src call ctx pos expressionTypeList = .hit args stop tr)
    (hs : scan src stop .normal ctx.mode = .ok t) (veto : excludesTypeArguments t.kind = true) :
    eval src call ctx pos (opt typeArgumentsInExpression) = .hit none pos {} := by
  rw [eval_opt, typeArgumentsInExpression_result, list, typeProbeReply, hs]
  simp [typeFollowLabel, veto, optReply]

end Spec.TypeScript.Full
