import Spec.TypeScript.Combinators
import Spec.TypeScript.EvalScope
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def computedNameFinish (src : Source) (ctx : Context) (pos : Nat) (left : Token)
    (child : Reply Node) : Reply Node :=
  match cutReply left.span.stop child with
  | .fail why => .fail why
  | .hit value next first =>
    match scan src next .normal ctx.mode with
    | .error e => .fail (.lexical e)
    | .ok right =>
      if right.kind = .rightBracket then
        .hit (Node.inContext ctx ⟨left.span.start, right.span.stop⟩ .computedPropertyName
          (.child value .nil)) right.span.stop
          ⟨left :: (first.tokens ++ [right]),
            ⟨.computed_name, "brackets", pos, right.span.stop⟩ :: first.marks⟩
      else .fail (.syntaxError next)

def computedNameReply (src : Source) (ctx : Context) (pos : Nat)
    (expression : Nat → Reply Node) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok left =>
    if left.kind = .leftBracket then
      computedNameFinish src ctx pos left (expression left.span.stop)
    else .fail .miss

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem computedNameFinish_committed {left : Token} {child : Reply Node} :
    computedNameFinish src ctx pos left child ≠ .fail .miss := by
  unfold computedNameFinish cutReply
  cases child with
  | fail why => cases why <;> simp
  | hit v q first =>
    dsimp only
    split
    · simp
    split <;> simp

theorem eval_computedName :
    eval src call ctx pos computedName =
      computedNameReply src ctx pos (call .expression (ctx.enter .allowIn)) := by
  rw [computedName, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, Form.delimited,
    eval, eval, tok, eval, computedNameReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok left =>
    by_cases hk : left.kind = .leftBracket
    · have he : left.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      rw [eval, eval_cut, eval_within, eval_ref, computedNameFinish]
      cases cutReply left.span.stop (call .expression (ctx.enter .allowIn) left.span.stop) with
      | fail => rfl
      | hit value next first =>
        simp only [tok, eval]
        cases scan src next .normal ctx.mode with
        | error => rfl
        | ok right =>
          by_cases hr : right.kind = .rightBracket <;>
            simp [hr, markReply, Enclosed.span, Derivation.append]
    · simp [hk, markReply]

theorem run_incremental_computed_name (d : Nat) (he : extra .computed_name = true) :
    run (incremental extra) src (d + 1) .computed_name ctx pos =
      computedNameReply src ctx pos
        (run (incremental extra) src d .expression (ctx.enter .allowIn)) := by
  rw [run, incremental_step (body := computedName) he rfl]
  exact eval_computedName (call := run (incremental extra) src d)

end Spec.TypeScript.Full
