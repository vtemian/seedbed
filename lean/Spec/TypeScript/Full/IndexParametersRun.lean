import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ArgumentsRun
import Spec.TypeScript.Full.ImportTokenRun
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def indexFinish (src : Read.Input) (ctx : Context) (start : Nat)
    (items : Items Node) : Reply Delimited :=
  match typeCloseReply src ctx items.span.stop .rightBracket with
  | .fail why => .fail why
  | .hit right stop tr => .hit ⟨⟨start, right.span.stop⟩, items⟩ stop tr

def indexParametersReply (src : Read.Input) (ctx : Context) (pos : Nat)
    (call : Call Value) : Reply Delimited :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok left =>
    if left.kind = .leftBracket then
      let inner := ctx.enter .indexParameters
      markReply .index_parameters "brackets" pos
        (prependReply {tokens := [left]}
          (commaCollect src inner (emptyArrayItems left.span.stop)
            (call .parameter inner) (indexFinish src inner left.span.start)))
    else .fail .miss

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos start : Nat}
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
    Doc.eval src.entry src.bytes call ctx pos indexParameters = indexParametersReply src ctx pos call := by
  rw [indexParameters, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Form.delimited, Doc.eval, Doc.eval, tok, Doc.eval,
    indexParametersReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok left =>
    by_cases hk : left.kind = .leftBracket
    case neg => simp [hk, markReply]
    have he : left.kind ≠ .eof := by rw [hk]; decide
    simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
    rw [Doc.eval, Doc.eval_cut, Doc.eval_within, eval_commaItemsTail (src := src) _ rfl]
    simp only [commaCollect, Doc.eval_ref]
    cases hi : commaItemsTail src (ctx.enter .indexParameters) (emptyArrayItems left.span.stop)
        (call .parameter (ctx.enter .indexParameters)) with
    | fail why =>
      cases why
      case miss => exact False.elim (commaItemsTail_committed hi)
      all_goals rfl
    | hit done next body =>
      simp only [cutReply, bindReply, indexFinish, commaItemsTail_span hi, indexClose_eq]
      rw [Doc.eval_cut, eval_typeCloseReply (src := src) (kind := .rightBracket) (by decide), import_cut_close]
      cases typeCloseReply src ctx next .rightBracket <;> rfl

theorem run_incremental_index_parameters (d : Nat) (on : extra .index_parameters = true) :
    Read.run (incremental extra) src (d + 1) .index_parameters ctx pos =
      indexParametersReply src ctx pos (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := indexParameters) on rfl (by decide), Read.eval]
  exact eval_indexParameters (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
