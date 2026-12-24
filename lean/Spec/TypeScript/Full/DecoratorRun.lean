import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.InitializerRun
import Spec.TypeScript.EvalScope

namespace Spec.TypeScript.Full

open Initial

def decoratorFinish (ctx : Context) (pos : Nat) (item : Token) (child : Reply Node) : Reply Node :=
  match cutReply item.span.stop child with
  | .fail why => .fail why
  | .hit value stop tr =>
    .hit (Node.inContext ctx ⟨item.span.start, stop⟩ .decorator (.child value .nil)) stop
      ⟨item :: tr.tokens, ⟨.decorator, "at", pos, stop⟩ :: tr.marks⟩

def decoratorReply (src : Read.Input) (ctx : Context) (pos : Nat)
    (read : Nat → Reply Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .at then decoratorFinish ctx pos t
      (recoverExpression src ctx t.span.stop (read t.span.stop))
    else .fail .miss

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem decoratorFinish_missing (start : Nat) (item : Token) :
    decoratorFinish ctx start item (missingExpressionReply src ctx pos) =
      missingExpressionReply src ctx pos := by
  unfold missingExpressionReply
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal <;> rfl

private theorem eval_decoratorOperand :
    Doc.eval (owner := .decorator) src.entry src.bytes call ctx pos
      (.choice (.ref .decorator_expression) missingExpression) =
      recoverExpression src ctx pos (call .decorator_expression ctx pos) := by
  rw [Doc.eval_choice, Doc.eval_ref, missingExpression_result]
  rfl

theorem eval_decorator :
    Doc.eval src.entry src.bytes call ctx pos decorator = decoratorReply src ctx pos (call .decorator_expression ctx) := by
  rw [decorator, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext, Doc.eval, tok, Doc.eval, decoratorReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .at
    · have he : t.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      rw [Doc.eval, Doc.eval_cut, eval_decoratorOperand (src := src), decoratorFinish]
      cases cutReply t.span.stop (recoverExpression src ctx t.span.stop
          (call .decorator_expression ctx t.span.stop)) <;>
        simp [Doc.eval_here, markReply, Derivation.append]
    · simp [hk, markReply]

theorem run_incremental_decorator_expression (d : Nat)
    (on : extra .decorator_expression = true) :
    Read.run (incremental extra) src (d + 1) .decorator_expression ctx pos =
      markReply .decorator_expression "operand" pos
        (Read.run (incremental extra) src d .left_hand_side (ctx.enter .decorator) pos) := by
  rw [Read.incremental_step (body := decoratorExpression) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos decoratorExpression = _
  rw [decoratorExpression, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_within, Doc.eval_ref]

theorem run_incremental_decorator (d : Nat) (on : extra .decorator = true) :
    Read.run (incremental extra) src (d + 1) .decorator ctx pos =
      decoratorReply src ctx pos (Read.run (incremental extra) src d .decorator_expression ctx) := by
  rw [Read.incremental_step (body := decorator) on rfl (by decide), Read.eval]
  exact eval_decorator (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
