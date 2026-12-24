import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TypeFollowEval
import Spec.TypeScript.Full.TypeListEval
import Spec.TypeScript.Full.TypeRollback

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {args : Delimited}

def typeProbeReply (src : Read.Input) (ctx : Context) : Reply Delimited → Reply Delimited
  | .fail reason => .fail reason.speculate
  | .hit value next first =>
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes next .normal with
    | .error _ => .fail .miss
    | .ok t =>
      match typeFollowLabel src ctx t with
      | none => .fail .miss
      | some label => .hit value next
          { first with marks := first.marks ++ [⟨.type_arguments_in_expression, label, next, next⟩] }

theorem typeArgumentsInExpression_result :
    Doc.eval src.entry src.bytes call ctx pos typeArgumentsInExpression =
      typeProbeReply src ctx (Doc.eval src.entry src.bytes call ctx pos expressionTypeList) := by
  rw [typeArgumentsInExpression, Doc.eval, Doc.eval, Doc.eval]
  cases Doc.eval src.entry src.bytes call ctx pos expressionTypeList with
  | fail => rfl
  | hit value next first =>
    rw [typeProbeReply]
    dsimp only
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes next .normal with
    | error => rw [canFollowTypeArguments_error hs]; rfl
    | ok t =>
      rw [canFollowTypeArguments_result hs]
      cases hf : typeFollowLabel src ctx t <;> simp [hf, Derivation.append, Failure.speculate]

theorem typeArgumentsInExpression_hit :
    Doc.eval src.entry src.bytes call ctx pos typeArgumentsInExpression = .hit args stop tr ↔
      ∃ first t label, Doc.eval src.entry src.bytes call ctx pos expressionTypeList = .hit args stop first ∧
        Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal = .ok t ∧ typeFollowLabel src ctx t = some label ∧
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
    (list : Doc.eval src.entry src.bytes call ctx pos expressionTypeList = .hit args stop tr)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal = .ok t) (veto : excludesTypeArguments t.kind = true) :
    Doc.eval src.entry src.bytes call ctx pos (opt typeArgumentsInExpression) = .hit none pos {} := by
  rw [Doc.eval_opt, typeArgumentsInExpression_result, list, typeProbeReply, hs]
  simp [typeFollowLabel, veto, optReply]

end Spec.TypeScript.Full
