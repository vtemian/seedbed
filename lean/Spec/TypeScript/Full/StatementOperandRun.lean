import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadJump
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.StatementStopRun
import Spec.TypeScript.Full.ImportTokenRun
import Spec.TypeScript.Full.ArrayItemsRun

namespace Spec.TypeScript.Full

open Initial

def statementFinish (src : Read.Input) (ctx : Context) (pos d : Nat) (build : Nat → Node) : Reply Node :=
  bindReply (Read.checkedStopReply src ctx pos d) (fun stop last => .hit (build stop) last {})

def statementValue (src : Read.Input) (ctx : Context) (d : Nat)
    (build : Node → Nat → Node) (child : Reply Node) : Reply Node :=
  bindReply child (fun value pos => statementFinish src ctx pos d (build value))

def statementRead (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  recoverExpression src ctx pos (call .expression (ctx.enter .allowIn) pos)

def returnNode (ctx : Context) (start : Nat) (value : Option Node) (stop : Nat) : Node :=
  .inContext ctx ⟨start, stop⟩ .returnStatement (.optional value .nil)

def throwNode (ctx : Context) (start : Nat) (value : Node) (stop : Nat) : Node :=
  .inContext ctx ⟨start, stop⟩ .throwStatement (.child value .nil)

def statementExpressionNode (ctx : Context) (value : Node) (stop : Nat) : Node :=
  .inContext ctx ⟨value.span.start, stop⟩ .expressionStatement (.child value .nil)

def implicitThrowNode (ctx : Context) (pos : Nat) : Node :=
  .inContext ctx ⟨pos, pos⟩ .identifier (.derived .nil)

def jumpOperandNode (ctx : Context) (start : Nat) (throwing : Bool) (value : Node) : Nat → Node :=
  if throwing then throwNode ctx start value else returnNode ctx start (some value)

variable {src : Read.Input} {ctx : Context} {pos d : Nat} {call : Call Value} {r : Rule}

theorem eval_statementOperand :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos statementOperand = statementRead src ctx pos call := by
  rw [statementOperand, Doc.eval_within, Doc.eval_choice, Doc.eval_ref, missingExpression_result]
  rfl

theorem statementRead_committed : statementRead src ctx pos call ≠ .fail .miss := by
  unfold statementRead recoverExpression missingExpressionReply
  cases call .expression (ctx.enter .allowIn) pos with
  | hit => simp [choiceReply]
  | fail why => cases why <;> cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal <;> simp [choiceReply]

theorem statementValue_missing (build : Node → Nat → Node) :
    statementValue src ctx d build (missingExpressionReply src ctx pos) =
      missingExpressionReply src ctx pos := by
  unfold missingExpressionReply
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal <;> rfl

end Spec.TypeScript.Full
