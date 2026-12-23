import Spec.TypeScript.Full.ArgumentsRun
import Spec.TypeScript.Full.ImportTokenRun
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def indexFinish (src : Source) (ctx : Context) (start : Nat)
    (items : Items Node) : Reply Delimited :=
  match typeCloseReply src ctx items.span.stop .rightBracket with
  | .fail why => .fail why
  | .hit right stop tr => .hit ⟨⟨start, right.span.stop⟩, items⟩ stop tr

def indexParametersReply (src : Source) (ctx : Context) (pos : Nat)
    (call : Call Value) : Reply Delimited :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok left =>
    if left.kind = .leftBracket then
      let inner := ctx.enter .indexParameters
      markReply .index_parameters "brackets" pos
        (prependReply {tokens := [left]}
          (commaCollect src inner (emptyArrayItems left.span.stop)
            (call .parameter inner) (indexFinish src inner left.span.start)))
    else .fail .miss

variable {src : Source} {call : Call Value} {ctx : Context} {pos start : Nat}
  {items : Items Node} {extra : Rule → Bool}

theorem indexFinish_committed : indexFinish src ctx start items ≠ .fail .miss := by
  rw [indexFinish]
  split
  next h => intro e; cases e; exact typeCloseReply_committed h
  · simp

theorem indexFinish_settled (owner : Rule) :
    indexFinish src ctx start items ≠ .fail (.pending owner) := by
  rw [indexFinish]
  split
  next h => intro e; cases e; exact typeCloseReply_settled owner h
  · simp

private theorem indexClose_eq :
    typeCloseReply src (ctx.enter .indexParameters) pos .rightBracket =
      typeCloseReply src ctx pos .rightBracket := by
  unfold typeCloseReply typeCloseRequired
  rw [Context.enter_mode]
  rfl

theorem eval_indexParameters :
    eval src call ctx pos indexParameters = indexParametersReply src ctx pos call := by
  rw [indexParameters, eval_tag, ite_eq_left (by rfl), eval, Form.delimited, eval, eval, tok, eval,
    indexParametersReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok left =>
    by_cases hk : left.kind = .leftBracket
    case neg => simp [hk, markReply]
    have he : left.kind ≠ .eof := by rw [hk]; decide
    simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
    rw [eval, eval_cut, eval_within, eval_commaItemsTail _ rfl]
    simp only [commaCollect, eval_ref]
    cases hi : commaItemsTail src (ctx.enter .indexParameters) (emptyArrayItems left.span.stop)
        (call .parameter (ctx.enter .indexParameters)) with
    | fail why =>
      cases why
      case miss => exact False.elim (commaItemsTail_committed hi)
      all_goals rfl
    | hit done next body =>
      simp only [cutReply, bindReply, indexFinish, commaItemsTail_span hi, indexClose_eq]
      rw [eval_cut, eval_typeCloseReply (kind := .rightBracket) (by decide), import_cut_close]
      cases typeCloseReply src ctx next .rightBracket <;> rfl

theorem run_incremental_index_parameters (d : Nat) (on : extra .index_parameters = true) :
    run (incremental extra) src (d + 1) .index_parameters ctx pos =
      indexParametersReply src ctx pos (run (incremental extra) src d) := by
  rw [run, incremental_step (body := indexParameters) on rfl]
  exact eval_indexParameters (call := run (incremental extra) src d)

end Spec.TypeScript.Full
