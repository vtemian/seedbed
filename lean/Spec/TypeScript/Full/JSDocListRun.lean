import Spec.TypeScript.Full.TypeCloseRun
import Spec.TypeScript.Full.JSDocItemRun

namespace Spec.TypeScript.Full

open Initial

def jsdocListClose (src : Read.Input) (ctx : Context) (start : Nat)
    (items : Items Node) : Reply Delimited :=
  match typeCloseReply src ctx items.span.stop .rightParen with
  | .fail why => .fail why
  | .hit right stop last => .hit ⟨⟨start, right.span.stop⟩, jsdocItems items⟩ stop last

def jsdocCollect (src : Read.Input) (ctx : Context) (start : Nat) (read : Nat → Reply Node)
    (items : Items Node) : Reply Delimited :=
  commaCollect src ctx items (jsdocElement src (ctx.enter .type) read) (jsdocListClose src ctx start)

def jsdocListReply (src : Read.Input) (ctx : Context) (pos : Nat)
    (read : Nat → Reply Node) : Reply Delimited :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok left =>
    if left.kind = .leftParen then markReply .jsdoc_parameters "list" pos
      (prependReply {tokens := [left]}
        (jsdocCollect src ctx left.span.start read (emptyArrayItems left.span.stop)))
    else .fail .miss

variable {src : Read.Input} {ctx : Context} {pos start : Nat} {call : Call Value}
  {items : Items Node} {read : Nat → Reply Node} {extra : Rule → Bool}

theorem jsdocCollect_step (progress : ArrayProgress src read) :
    jsdocCollect src ctx start read items =
      match read items.span.stop with
      | .fail .miss => jsdocListClose src ctx start items
      | .fail why => .fail why
      | .hit value q first =>
        prependReply first (bindReply (jsdocPrefetch src (ctx.enter .type) value q) fun v after =>
          bindReply (commaAfterReply src ctx items v after) fun next _ =>
            if next.trailingComma then jsdocCollect src ctx start read next
            else jsdocListClose src ctx start next) := by
  have step : ArrayProgress src (jsdocElement src (ctx.enter .type) read) :=
    jsdocElement_progress progress
  rw [jsdocCollect, commaCollect_step step.comma, jsdocElement]
  cases read items.span.stop with
  | fail why => cases why <;> rfl
  | hit v q first =>
    simp only [bindReply]
    cases pre : jsdocPrefetch src (ctx.enter .type) v q with
    | fail why =>
      obtain ⟨_, rfl⟩ := jsdocPrefetch_failure pre
      rfl
    | hit value after tail =>
      dsimp only
      cases commaAfterReply src ctx items value after with
      | fail => rfl
      | hit next stop more =>
        simp only [jsdocCollect]
        cases (if next.trailingComma then commaCollect src ctx next
            (jsdocElement src (ctx.enter .type) read) (jsdocListClose src ctx start)
          else jsdocListClose src ctx start next) <;> simp [prependReply, Derivation.append]

theorem eval_jsdocParameters :
    Doc.eval src.entry src.bytes call ctx pos jsdocParameters =
      jsdocListReply src ctx pos (call .jsdoc_parameter (ctx.enter .type)) := by
  rw [jsdocParameters, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Form.delimited, Doc.eval,
    Doc.eval, tok, Doc.eval, jsdocListReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok left =>
    by_cases hk : left.kind = .leftParen
    case neg => simp [hk, markReply]
    have he : left.kind ≠ .eof := by rw [hk]; decide
    simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
    rw [Doc.eval, Doc.eval_cut, Doc.eval_within,
      eval_commaItemsTail (src := src) (ctx := ctx.enter .type) (outer := ctx) jsdocListItem rfl]
    simp only [jsdocCollect, commaCollect, eval_jsdocListItem (src := src)]
    cases hi : commaItemsTail src ctx (emptyArrayItems left.span.stop)
        (jsdocElement src (ctx.enter .type) (call .jsdoc_parameter (ctx.enter .type))) with
    | fail why =>
      cases why
      case miss => exact False.elim (commaItemsTail_committed hi)
      all_goals rfl
    | hit done next body =>
      simp only [cutReply, Doc.eval_cut,
        eval_typeCloseReply (src := src) (kind := .rightParen) (by decide),
        bindReply, jsdocListClose, commaItemsTail_span hi]
      cases close : typeCloseReply src ctx next .rightParen with
      | fail why =>
        cases why
        case miss => exact False.elim (typeCloseReply_committed close)
        all_goals rfl
      | hit => rfl

theorem run_incremental_jsdoc_parameters (d : Nat) (on : extra .jsdoc_parameters = true) :
    Read.run (incremental extra) src (d + 1) .jsdoc_parameters ctx pos =
      jsdocListReply src ctx pos
        (Read.run (incremental extra) src d .jsdoc_parameter (ctx.enter .type)) := by
  rw [Read.incremental_step (body := jsdocParameters) on rfl (by decide), Read.eval]
  exact eval_jsdocParameters (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
