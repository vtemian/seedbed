import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.JSDocParameterRun
import Spec.TypeScript.Full.CommaItemsRun

namespace Spec.TypeScript.Full

open Initial

def jsdocListClose (src : Read.Input) (ctx : Context) (left : Token) : Reply Delimited :=
  match typeCloseReply src ctx left.span.stop .rightParen with
  | .fail why => .fail why
  | .hit right stop last =>
    .hit ⟨⟨left.span.start, right.span.stop⟩, emptyArrayItems left.span.stop⟩ stop last

def jsdocListAfter (src : Read.Input) (ctx : Context) (left : Token) (why : Failure) :
    Reply Delimited :=
  match why with
  | .miss => jsdocListClose src ctx left
  | reason => .fail reason

def jsdocListIssue (src : Read.Input) (ctx : Context) (d pos : Nat) : Failure :=
  match d with
  | 0 => .exhausted
  | d + 1 => jsdocParameterIssue src (ctx.enter .type) pos d

def jsdocListReply (src : Read.Input) (ctx : Context) (pos : Nat)
    (read : Nat → Failure) : Reply Delimited :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok left =>
    if left.kind = .leftParen then markReply .jsdoc_parameters "list" pos
      (prependReply {tokens := [left]} (jsdocListAfter src ctx left (read left.span.stop)))
    else .fail .miss

variable {src : Read.Input} {ctx : Context} {pos d : Nat} {call : Call Value}
  {extra : Rule → Bool}

theorem incremental_jsdoc_parameter_unavailable (on : extra .jsdoc_parameter = true)
    (off : extra .jsdoc_parameter_type = false) :
    Read.run (incremental extra) src d .jsdoc_parameter (ctx.enter .type) pos =
      .fail (jsdocListIssue src ctx d pos) := by
  cases d with
  | zero => rfl
  | succ d => exact run_incremental_jsdoc_parameter d on off

theorem eval_jsdocParameters
    (blocked : ∀ q, call .jsdoc_parameter (ctx.enter .type) q = .fail (jsdocListIssue src ctx d q)) :
    Doc.eval src.entry src.bytes call ctx pos jsdocParameters =
      jsdocListReply src ctx pos (jsdocListIssue src ctx d) := by
  rw [jsdocParameters, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Form.delimited, Doc.eval, Doc.eval,
    tok, Doc.eval, jsdocListReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .leftParen
    case neg => simp [hk, markReply]
    have he : t.kind ≠ .eof := by rw [hk]; decide
    simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
    rw [Doc.eval, Doc.eval_cut, Doc.eval,
      eval_commaItemsTail (src := src) (ctx := ctx.enter .type) (outer := ctx) jsdocListItem rfl, commaItemsTail]
    have miss := blocked t.span.stop
    have read : Doc.eval src.entry src.bytes call (ctx.enter .type) t.span.stop jsdocListItem =
        .fail (jsdocListIssue src ctx d t.span.stop) := by
      rw [jsdocListItem, Doc.eval, Doc.eval, Doc.eval_ref, miss]
    simp only [emptyArrayItems, read]
    cases jsdocListIssue src ctx d t.span.stop
    case miss =>
      simp only [cutReply, jsdocListAfter, jsdocListClose, Doc.eval_cut,
        eval_typeCloseReply (src := src) (kind := .rightParen) (by decide)]
      cases close : typeCloseReply src ctx t.span.stop .rightParen with
      | fail why => cases why <;> first | rfl | exact False.elim (typeCloseReply_committed close)
      | hit => simp [markReply, jsdocItems, prependReply, Enclosed.span, Derivation.append,
          emptyArrayItems]
    all_goals rfl

theorem run_incremental_jsdoc_parameters (d : Nat) (on : extra .jsdoc_parameters = true)
    (param : extra .jsdoc_parameter = true) (off : extra .jsdoc_parameter_type = false) :
    Read.run (incremental extra) src (d + 1) .jsdoc_parameters ctx pos =
      jsdocListReply src ctx pos (jsdocListIssue src ctx d) := by
  rw [Read.incremental_step (body := jsdocParameters) on rfl (by decide), Read.eval]
  exact eval_jsdocParameters (src := src) (call := Read.run (incremental extra) src d)
    (fun _ => incremental_jsdoc_parameter_unavailable param off)

end Spec.TypeScript.Full
