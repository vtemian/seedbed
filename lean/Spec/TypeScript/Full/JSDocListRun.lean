import Spec.TypeScript.Full.JSDocParameterRun
import Spec.TypeScript.Full.CommaItemsRun

namespace Spec.TypeScript.Full

open Initial

def jsdocListClose (src : Source) (ctx : Context) (left : Token) : Reply Delimited :=
  match typeCloseReply src ctx left.span.stop .rightParen with
  | .fail why => .fail why
  | .hit right stop last =>
    .hit ⟨⟨left.span.start, right.span.stop⟩, emptyArrayItems left.span.stop⟩ stop last

def jsdocListAfter (src : Source) (ctx : Context) (left : Token) (why : Failure) :
    Reply Delimited :=
  match why with
  | .miss => jsdocListClose src ctx left
  | reason => .fail reason

def jsdocListIssue (src : Source) (ctx : Context) (d pos : Nat) : Failure :=
  match d with
  | 0 => .exhausted
  | d + 1 => jsdocParameterIssue src (ctx.enter .type) pos d

def jsdocListReply (src : Source) (ctx : Context) (pos : Nat)
    (read : Nat → Failure) : Reply Delimited :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok left =>
    if left.kind = .leftParen then markReply .jsdoc_parameters "list" pos
      (prependReply {tokens := [left]} (jsdocListAfter src ctx left (read left.span.stop)))
    else .fail .miss

variable {src : Source} {ctx : Context} {pos d : Nat} {call : Call Value}
  {extra : Rule → Bool}

theorem incremental_jsdoc_parameter_unavailable (on : extra .jsdoc_parameter = true)
    (off : extra .jsdoc_parameter_type = false) :
    run (incremental extra) src d .jsdoc_parameter (ctx.enter .type) pos =
      .fail (jsdocListIssue src ctx d pos) := by
  cases d with
  | zero => rfl
  | succ d => exact run_incremental_jsdoc_parameter d on off

theorem eval_jsdocParameters
    (blocked : ∀ q, call .jsdoc_parameter (ctx.enter .type) q = .fail (jsdocListIssue src ctx d q)) :
    eval src call ctx pos jsdocParameters =
      jsdocListReply src ctx pos (jsdocListIssue src ctx d) := by
  rw [jsdocParameters, eval_tag, ite_eq_left (by rfl), eval, Form.delimited, eval, eval,
    tok, eval, jsdocListReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .leftParen
    case neg => simp [hk, markReply]
    have he : t.kind ≠ .eof := by rw [hk]; decide
    simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
    rw [eval, eval_cut, eval,
      eval_commaItemsTail (ctx := ctx.enter .type) (outer := ctx) jsdocListItem rfl, commaItemsTail]
    have miss := blocked t.span.stop
    have read : eval src call (ctx.enter .type) t.span.stop jsdocListItem =
        .fail (jsdocListIssue src ctx d t.span.stop) := by
      rw [jsdocListItem, eval, eval, eval_ref, miss]
    simp only [emptyArrayItems, read]
    cases jsdocListIssue src ctx d t.span.stop
    case miss =>
      simp only [cutReply, jsdocListAfter, jsdocListClose, eval_cut,
        eval_typeCloseReply (kind := .rightParen) (by decide)]
      cases close : typeCloseReply src ctx t.span.stop .rightParen with
      | fail why => cases why <;> first | rfl | exact False.elim (typeCloseReply_committed close)
      | hit => simp [markReply, jsdocItems, prependReply, Enclosed.span, Derivation.append,
          emptyArrayItems]
    all_goals rfl

theorem run_incremental_jsdoc_parameters (d : Nat) (on : extra .jsdoc_parameters = true)
    (param : extra .jsdoc_parameter = true) (off : extra .jsdoc_parameter_type = false) :
    run (incremental extra) src (d + 1) .jsdoc_parameters ctx pos =
      jsdocListReply src ctx pos (jsdocListIssue src ctx d) := by
  rw [run, incremental_step (body := jsdocParameters) on rfl]
  exact eval_jsdocParameters (call := run (incremental extra) src d)
    (fun _ => incremental_jsdoc_parameter_unavailable param off)

end Spec.TypeScript.Full
