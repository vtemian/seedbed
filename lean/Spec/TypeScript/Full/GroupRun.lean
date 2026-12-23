import Spec.TypeScript.Combinators
import Spec.TypeScript.EvalScope
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def groupFinish (src : Source) (ctx : Context) (pos : Nat) (left : Token) (child : Reply Node) :
    Reply Node :=
  match cutReply left.span.stop child with
  | .fail why => .fail why
  | .hit value next first =>
    match scan src next .normal ctx.mode with
    | .error e => .fail (.lexical e)
    | .ok right =>
      if right.kind = .rightParen then
        .hit (Node.group ctx ⟨left.span.start, right.span.stop⟩ value) right.span.stop
          ⟨left :: (first.tokens ++ [right]),
            ⟨.primary_expression, "group", pos, right.span.stop⟩ :: first.marks⟩
      else .fail (.syntaxError next)

def groupReply (src : Source) (ctx : Context) (pos : Nat)
    (expression : Nat → Reply Node) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok left =>
    if left.kind = .leftParen then groupFinish src ctx pos left (expression left.span.stop)
    else .fail .miss

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat}

theorem groupFinish_committed {left : Token} {child : Reply Node} :
    groupFinish src ctx pos left child ≠ .fail .miss := by
  unfold groupFinish cutReply
  cases child with
  | fail why => cases why <;> simp
  | hit v q first =>
    dsimp only
    split
    · simp
    split <;> simp

theorem eval_parenthesizedExpression :
    eval src call ctx pos parenthesizedExpression =
      groupReply src ctx pos (call .expression (ctx.enter .allowIn)) := by
  rw [parenthesizedExpression, eval_tag, ite_eq_left (by rfl), eval_mapWithContext,
    eval, tok, eval, groupReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok left =>
    by_cases hk : left.kind = .leftParen
    · have he : left.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      rw [eval, eval_cut, eval_within, eval_ref, groupFinish]
      cases cutReply left.span.stop (call .expression (ctx.enter .allowIn) left.span.stop) with
      | fail => rfl
      | hit value next first =>
        simp only [tok, eval]
        cases scan src next .normal ctx.mode with
        | error => rfl
        | ok right =>
          by_cases hr : right.kind = .rightParen <;>
            simp [hr, markReply, Derivation.append]
    · simp [hk, markReply]

end Spec.TypeScript.Full
