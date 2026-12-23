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

def arrowResult (src : Source) (ctx : Context) (pos d : Nat) (isAsync : Bool) (label : String)
    (call : Call Value) : Reply Node :=
  match attemptReply (simpleArrowRead src ctx pos d isAsync) with
  | .fail why => .fail why
  | .hit head stop first =>
    let inner := ctx.enter (.conciseArrow isAsync)
    arrowFinish ctx pos label head first (recoverExpression src inner stop (call .concise_body inner stop))

variable {src : Source} {call : Call Value} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

theorem recoverExpression_committed {a : Reply Node} :
    recoverExpression src ctx pos a ≠ .fail .miss := by
  cases a with
  | hit => intro h; cases h
  | fail why =>
    cases why <;> try (intro h; cases h)
    rw [recoverExpression_miss]
    unfold missingExpressionReply
    cases scan src pos .normal ctx.mode <;> intro h <;> cases h

theorem arrowFinish_missing (outer : Context) (p : Nat) (name : String) (head : ArrowHead)
    (tr : Derivation) :
    arrowFinish outer p name head tr (missingExpressionReply src ctx pos) =
      missingExpressionReply src ctx pos := by
  unfold missingExpressionReply
  cases scan src pos .normal ctx.mode <;> rfl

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
    eval src call ctx pos (arrowBody isAsync) =
      recoverExpression src (ctx.enter (.conciseArrow isAsync)) pos
        (call .concise_body (ctx.enter (.conciseArrow isAsync)) pos) := by
  rw [arrowBody, eval_within, eval_choice, eval_ref, missingExpression_result]
  rfl

theorem eval_simpleArrow (d : Nat) (label : Alternative .arrow_function) (isAsync : Bool)
    (active : enabled .arrow_function label ctx = true) :
    eval src (run (incremental extra) src d) ctx pos (simpleArrow label isAsync) =
      arrowResult src ctx pos d isAsync label.val (run (incremental extra) src d) := by
  rw [simpleArrow, eval_tag, ite_eq_left active, eval_mapWithContext, eval, eval_attempt,
    eval_simpleArrowRead, arrowResult]
  cases attemptReply (simpleArrowRead src ctx pos d isAsync) with
  | fail => rfl
  | hit head stop first =>
    dsimp only
    rw [eval_arrowBody]
    cases recoverExpression src (ctx.enter (.conciseArrow isAsync)) stop
      (run (incremental extra) src d .concise_body (ctx.enter (.conciseArrow isAsync)) stop) <;> rfl

theorem run_incremental_arrow_function (d : Nat) (on : extra .arrow_function = true)
    (parens : extra .parenthesized_head = false) (types : extra .generic_arrow_head = false) :
    run (incremental extra) src (d + 1) .arrow_function ctx pos =
      choiceReply (arrowResult src ctx pos d false "simple" (run (incremental extra) src d))
        (choiceReply (arrowResult src ctx pos d true "async_simple" (run (incremental extra) src d))
          (.fail (delimitedResult src ctx pos d))) := by
  rw [run, incremental_step (body := arrowFunction) on rfl]
  change eval src (run (incremental extra) src d) ctx pos arrowFunction = _
  rw [arrowFunction, eval_choice, eval_simpleArrow _ _ _ rfl, eval_choice,
    eval_simpleArrow _ _ _ rfl, eval_choice, eval_delimitedArrow _ _ _ _ rfl parens types,
    eval_choice, eval_delimitedArrow _ _ _ _ rfl parens types, eval_choice,
    eval_delimitedArrow _ _ _ _ rfl parens types, eval_delimitedArrow _ _ _ _ rfl parens types,
    delimited_choice]

end Spec.TypeScript.Full
