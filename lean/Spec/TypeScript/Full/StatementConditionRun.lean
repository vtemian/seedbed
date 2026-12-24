import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.StatementOperandRun

namespace Spec.TypeScript.Full

open Initial

def branchBody (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  recoverExpression src ctx pos (call .statement ctx pos)

def conditionReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .leftParen) fun _ p =>
    bindReply (statementRead src ctx p call) fun test q =>
      bindReply (typeCloseRequired src ctx q .rightParen) fun _ stop => .hit test stop {}

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {r : Rule}

theorem eval_statementBody :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos statementBody = branchBody src ctx pos call := by
  rw [statementBody, Doc.eval_choice, Doc.eval_ref, missingExpression_result]
  rfl

theorem branchBody_committed : branchBody src ctx pos call ≠ .fail .miss := by
  unfold branchBody recoverExpression missingExpressionReply
  cases call .statement ctx pos with
  | hit => simp [choiceReply]
  | fail why => cases why <;> cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal <;> simp [choiceReply]

private theorem cutStatementRead :
    cutReply pos (statementRead src ctx pos call) = statementRead src ctx pos call :=
  import_cut_stable _ _ statementRead_committed

theorem eval_statementCondition :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos statementCondition = conditionReply src ctx pos call := by
  simp only [statementCondition, Form.delimited, Doc.eval_map, Doc.eval_seq, Doc.eval_cut,
    eval_importRequired (src := src) (by decide : TokenKind.leftParen ≠ .eof),
    eval_importRequired (src := src) (by decide : TokenKind.rightParen ≠ .eof), import_cut_required,
    eval_statementOperand (src := src), cutStatementRead, bindReply_assoc, bindReply_pure, conditionReply]

end Spec.TypeScript.Full
