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

def decoratorReply (src : Source) (ctx : Context) (pos : Nat)
    (read : Nat → Reply Node) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .at then decoratorFinish ctx pos t
      (recoverExpression src ctx t.span.stop (read t.span.stop))
    else .fail .miss

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem decoratorFinish_missing (start : Nat) (item : Token) :
    decoratorFinish ctx start item (missingExpressionReply src ctx pos) =
      missingExpressionReply src ctx pos := by
  unfold missingExpressionReply
  cases scan src pos .normal ctx.mode <;> rfl

private theorem eval_decoratorOperand :
    eval (owner := .decorator) src call ctx pos
      (.choice (.ref .decorator_expression) missingExpression) =
      recoverExpression src ctx pos (call .decorator_expression ctx pos) := by
  rw [eval_choice, eval_ref, missingExpression_result]
  rfl

theorem eval_decorator :
    eval src call ctx pos decorator = decoratorReply src ctx pos (call .decorator_expression ctx) := by
  rw [decorator, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval, tok, eval, decoratorReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .at
    · have he : t.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      rw [eval, eval_cut, eval_decoratorOperand, decoratorFinish]
      cases cutReply t.span.stop (recoverExpression src ctx t.span.stop
          (call .decorator_expression ctx t.span.stop)) <;>
        simp [eval_here, markReply, Derivation.append]
    · simp [hk, markReply]

theorem run_incremental_decorator_expression (d : Nat)
    (on : extra .decorator_expression = true) :
    run (incremental extra) src (d + 1) .decorator_expression ctx pos =
      markReply .decorator_expression "operand" pos
        (run (incremental extra) src d .left_hand_side (ctx.enter .decorator) pos) := by
  rw [run, incremental_step (body := decoratorExpression) on rfl]
  change eval src (run (incremental extra) src d) ctx pos decoratorExpression = _
  rw [decoratorExpression, eval_tag, ite_eq_left (by rfl), eval_within, eval_ref]

theorem run_incremental_decorator (d : Nat) (on : extra .decorator = true) :
    run (incremental extra) src (d + 1) .decorator ctx pos =
      decoratorReply src ctx pos (run (incremental extra) src d .decorator_expression ctx) := by
  rw [run, incremental_step (body := decorator) on rfl]
  exact eval_decorator (call := run (incremental extra) src d)

end Spec.TypeScript.Full
