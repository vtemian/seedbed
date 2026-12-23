import Spec.TypeScript.Full.StatementOperandRun

namespace Spec.TypeScript.Full

open Initial

def branchBody (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  recoverExpression src ctx pos (call .statement ctx pos)

def conditionReply (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .leftParen) fun _ p =>
    bindReply (statementRead src ctx p call) fun test q =>
      bindReply (typeCloseRequired src ctx q .rightParen) fun _ stop => .hit test stop {}

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {r : Rule}

theorem eval_statementBody :
    eval (owner := r) src call ctx pos statementBody = branchBody src ctx pos call := by
  rw [statementBody, eval_choice, eval_ref, missingExpression_result]
  rfl

theorem branchBody_committed : branchBody src ctx pos call ≠ .fail .miss := by
  unfold branchBody recoverExpression missingExpressionReply
  cases call .statement ctx pos with
  | hit => simp [choiceReply]
  | fail why => cases why <;> cases scan src pos .normal ctx.mode <;> simp [choiceReply]

private theorem cutStatementRead :
    cutReply pos (statementRead src ctx pos call) = statementRead src ctx pos call :=
  import_cut_stable _ _ statementRead_committed

theorem eval_statementCondition :
    eval (owner := r) src call ctx pos statementCondition = conditionReply src ctx pos call := by
  simp only [statementCondition, Form.delimited, eval_map, eval_seq, eval_cut,
    eval_importRequired (by decide : TokenKind.leftParen ≠ .eof),
    eval_importRequired (by decide : TokenKind.rightParen ≠ .eof), import_cut_required,
    eval_statementOperand, cutStatementRead, bindReply_assoc, bindReply_pure, conditionReply]

end Spec.TypeScript.Full
