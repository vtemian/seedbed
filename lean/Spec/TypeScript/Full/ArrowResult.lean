import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ArrowSimpleRun
import Spec.TypeScript.Full.DelimitedArrowRun
import Spec.TypeScript.Full.InitializerRun

namespace Spec.TypeScript.Full

open Initial

def arrowFinish (ctx : Context) (pos : Nat) (label : String) (head : ArrowHead)
    (first : Derivation) (body : Reply Node) : Reply Node :=
  match body with
  | .fail why => .fail why
  | .hit value stop last =>
    .hit (head.build ctx value) stop
      ⟨first.tokens ++ last.tokens, ⟨.arrow_function, label, pos, stop⟩ :: (first.marks ++ last.marks)⟩

def arrowResult (src : Read.Input) (ctx : Context) (pos d : Nat) (isAsync : Bool) (label : String)
    (call : Call Value) : Reply Node :=
  match attemptReply (simpleArrowRead src ctx pos d isAsync) with
  | .fail why => .fail why
  | .hit head stop first =>
    let inner := ctx.enter (.conciseArrow isAsync)
    arrowFinish ctx pos label head first (recoverExpression src inner stop (call .concise_body inner stop))

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

theorem recoverExpression_committed {a : Reply Node} :
    recoverExpression src ctx pos a ≠ .fail .miss := by
  cases a with
  | hit => intro h; cases h
  | fail why =>
    cases why <;> try (intro h; cases h)
    rw [recoverExpression_miss]
    unfold missingExpressionReply
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal <;> intro h <;> cases h

theorem arrowFinish_missing (outer : Context) (p : Nat) (name : String) (head : ArrowHead)
    (tr : Derivation) :
    arrowFinish outer p name head tr (missingExpressionReply src ctx pos) =
      missingExpressionReply src ctx pos := by
  unfold missingExpressionReply
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal <;> rfl

theorem arrowResult_choice {isAsync : Bool} {label : String} {head : ArrowHead} {stop : Nat}
    {first : Derivation} {rest : Reply Node}
    (hit : attemptReply (simpleArrowRead src ctx pos d isAsync) = .hit head stop first) :
    choiceReply (arrowResult src ctx pos d isAsync label call) rest =
      arrowFinish ctx pos label head first (recoverExpression src (ctx.enter (.conciseArrow isAsync))
        stop (call .concise_body (ctx.enter (.conciseArrow isAsync)) stop)) := by
  rw [arrowResult, hit]
  dsimp only
  have keep := recoverExpression_committed (src := src)
    (ctx := ctx.enter (.conciseArrow isAsync)) (pos := stop)
    (a := call .concise_body (ctx.enter (.conciseArrow isAsync)) stop)
  cases h : recoverExpression src (ctx.enter (.conciseArrow isAsync)) stop
      (call .concise_body (ctx.enter (.conciseArrow isAsync)) stop) with
  | hit => rfl
  | fail why =>
    cases why <;> try rfl
    exact False.elim (keep h)

theorem eval_arrowBody (isAsync : Bool) :
    Doc.eval src.entry src.bytes call ctx pos (arrowBody isAsync) =
      recoverExpression src (ctx.enter (.conciseArrow isAsync)) pos
        (call .concise_body (ctx.enter (.conciseArrow isAsync)) pos) := by
  rw [arrowBody, Doc.eval_within, Doc.eval_choice, Doc.eval_ref, missingExpression_result]
  rfl

theorem eval_simpleArrow (d : Nat) (label : Alternative .arrow_function) (isAsync : Bool)
    (active : enabled .arrow_function label ctx = true) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos (simpleArrow label isAsync) =
      arrowResult src ctx pos d isAsync label.val (Read.run (incremental extra) src d) := by
  rw [simpleArrow, Doc.eval_tag, ite_eq_left active, Doc.eval_mapWithContext, Doc.eval, Doc.eval_attempt,
    eval_simpleArrowRead (src := src), arrowResult]
  cases attemptReply (simpleArrowRead src ctx pos d isAsync) with
  | fail => rfl
  | hit head stop first =>
    dsimp only
    rw [eval_arrowBody (src := src)]
    cases recoverExpression src (ctx.enter (.conciseArrow isAsync)) stop
      (Read.run (incremental extra) src d .concise_body (ctx.enter (.conciseArrow isAsync)) stop) <;> rfl

theorem eval_arrowForm :
    Doc.eval src.entry src.bytes call ctx pos (JavaScript.arrowForm src.language) =
      let read := fun a : Body .arrow_function Node => Doc.eval src.entry src.bytes call ctx pos a
      choiceReply (read (simpleArrow ⟨"simple", by decide⟩ false))
        (choiceReply (read (simpleArrow ⟨"async_simple", by decide⟩ true))
          (choiceReply (read (delimitedArrow ⟨"parenthesized", by decide⟩ false false))
            (if src.language.typed then
              choiceReply (read (delimitedArrow ⟨"generic", by decide⟩ false true))
                (choiceReply (read (delimitedArrow ⟨"async_parenthesized", by decide⟩ true false))
                  (read (delimitedArrow ⟨"async_generic", by decide⟩ true true)))
            else choiceReply (read (delimitedArrow ⟨"async_parenthesized", by decide⟩ true false))
              (.fail .miss)))) := by
  unfold JavaScript.arrowForm
  cases src.language.typed <;> rfl

theorem run_incremental_arrow_function (d : Nat) (on : extra .arrow_function = true)
    (parens : extra .parenthesized_head = false) (types : extra .generic_arrow_head = false) :
    Read.run (incremental extra) src (d + 1) .arrow_function ctx pos =
      choiceReply (arrowResult src ctx pos d false "simple" (Read.run (incremental extra) src d))
        (choiceReply (arrowResult src ctx pos d true "async_simple" (Read.run (incremental extra) src d))
          (.fail (if src.language.typed then delimitedResult src ctx pos d else
            issueChoice (delimitedIssue src ctx pos d false false)
              (delimitedIssue src ctx pos d true false)))) := by
  rw [Read.incremental_step on (JavaScript.grammar_arrow _) (by decide), Read.eval, eval_arrowForm]
  dsimp only
  rw [eval_simpleArrow (src := src) _ _ _ rfl, eval_simpleArrow (src := src) _ _ _ rfl,
    eval_delimitedArrow (src := src) _ _ _ _ rfl parens types,
    eval_delimitedArrow (src := src) _ _ _ _ rfl parens types,
    eval_delimitedArrow (src := src) _ _ _ _ rfl parens types,
    eval_delimitedArrow (src := src) _ _ _ _ rfl parens types]
  split
  · rw [delimited_choice]
  cases delimitedIssue src ctx pos d true false <;>
    cases delimitedIssue src ctx pos d false false <;> rfl

end Spec.TypeScript.Full
