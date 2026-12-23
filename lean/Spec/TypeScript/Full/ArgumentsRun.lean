import Spec.TypeScript.Full.CommaCollect

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos start : Nat}
  {element : Nat → Reply Node} {items : Items Node} {extra : Rule → Bool}

def argumentsFinish (src : Source) (ctx : Context) (start : Nat) (items : Items Node) :
    Reply Delimited :=
  match scan src items.span.stop .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok right =>
    if right.kind = .rightParen then
      .hit ⟨⟨start, right.span.stop⟩, items⟩ right.span.stop {tokens := [right]}
    else .fail (.syntaxError items.span.stop)

def argumentsReply (src : Source) (ctx : Context) (pos : Nat)
    (element : Nat → Reply Node) : Reply Delimited :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok left =>
    if left.kind = .leftParen then
      markReply .arguments "parentheses" pos
        (prependReply {tokens := [left]}
          (commaCollect src ctx (emptyArrayItems left.span.stop) element
            (argumentsFinish src ctx left.span.start)))
    else .fail .miss

private theorem eval_argumentsClose :
    eval (owner := .arguments) src call ctx pos (.cut (tok .rightParen)) =
      match scan src pos .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok right =>
        if right.kind = .rightParen then .hit right right.span.stop {tokens := [right]}
        else .fail (.syntaxError pos) := by
  rw [eval_cut, tok, eval]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t => by_cases hk : t.kind = .rightParen <;> simp [hk, cutReply]

theorem eval_arguments :
    eval src call ctx pos arguments =
      argumentsReply src ctx pos (call .argument ctx) := by
  have active : enabled .arguments ⟨"parentheses", by decide⟩ ctx = true := rfl
  rw [arguments, eval_tag, ite_eq_left active, eval,
    Form.delimited, eval, eval, tok, eval, argumentsReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok left =>
    by_cases hk : left.kind = .leftParen
    · have he : left.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      rw [eval, eval_cut, eval_commaItemsTail _ rfl]
      simp only [eval_ref, commaCollect]
      cases hi : commaItemsTail src ctx (emptyArrayItems left.span.stop)
          (call .argument ctx) with
      | fail why =>
        cases why
        case miss => exact False.elim (commaItemsTail_committed hi)
        all_goals rfl
      | hit done next body =>
        simp only [cutReply, eval_argumentsClose, bindReply, argumentsFinish, commaItemsTail_span hi]
        cases scan src next .normal ctx.mode with
        | error => rfl
        | ok right =>
          by_cases ht : right.kind = .rightParen <;> simp only [ht, ↓reduceIte] <;> rfl
    · simp [hk, markReply]

theorem run_incremental_arguments (d : Nat)
    (he : extra .arguments = true) :
    run (incremental extra) src (d + 1) .arguments ctx pos =
      argumentsReply src ctx pos
        (run (incremental extra) src d .argument ctx) := by
  rw [run, incremental_step (body := arguments) he rfl]
  exact eval_arguments (call := run (incremental extra) src d)

end Spec.TypeScript.Full
