import Spec.TypeScript.Full.ControlRun

namespace Spec.TypeScript.Full

open Initial

def tryNode (ctx : Context) (start : Nat) (body : Node) (caught last : Option Node)
    (stop : Nat) : Node :=
  .inContext ctx ⟨start, stop⟩ .tryStatement (.child body (.optional caught (.optional last .nil)))

def tryFinal (ctx : Context) (call : Call Value) (start : Nat) (body : Node)
    (caught : Option Node) (pos : Nat) : Reply Node :=
  bindReply (optReply pos (call .finally_clause ctx pos)) fun last stop =>
    .hit (tryNode ctx start body caught last stop) stop {}

def tryAfterCatch (src : Source) (ctx : Context) (call : Call Value) (start : Nat)
    (body : Node) (caught : Option Node) (pos : Nat) : Reply Node :=
  bindReply (controlCheck src ctx pos (fun k => caught.isSome || k == .kwFinally))
    fun _ q => tryFinal ctx call start body caught q

def tryCatch (src : Source) (ctx : Context) (call : Call Value) (start : Nat) (body : Node)
    (pos : Nat) : Reply Node :=
  bindReply (optReply pos (call .catch_clause ctx pos)) (tryAfterCatch src ctx call start body)

def tryBody (src : Source) (ctx : Context) (call : Call Value) (start pos : Nat) : Reply Node :=
  bindReply (controlBlock src ctx call pos) (tryCatch src ctx call start)

variable {src : Source} {call : Call Value} {ctx : Context} {pos start : Nat}
  {extra : Rule → Bool}

private theorem handlerHead :
    eval (owner := .try_statement) src call ctx pos
      (.map Prod.fst (.validate (fun _ (caught, t) =>
        if caught.isSome || t.kind == .kwFinally then none else some t.span.start)
        (.seq (opt (.ref .catch_clause)) (.peek .normal)))) =
      bindReply (optReply pos (call .catch_clause ctx pos)) fun caught p =>
        bindReply (controlCheck src ctx p (fun k => caught.isSome || k == .kwFinally))
          fun _ q => .hit caught q {} := by
  rw [eval, eval, eval, eval_opt, eval_ref]
  cases optReply pos (call .catch_clause ctx pos) with
  | fail => rfl
  | hit caught p tr =>
    simp only [eval, controlCheck, import_bind_hit]
    cases scan src p .normal ctx.mode with
    | error => rfl
    | ok t =>
      cases h : (caught.isSome || t.kind == .kwFinally) <;>
        simp [h, bindReply, prependReply, Derivation.append]

private theorem eval_tryHandlers :
    eval src call ctx pos tryHandlers =
      bindReply (optReply pos (call .catch_clause ctx pos)) fun caught p =>
        bindReply (controlCheck src ctx p (fun k => caught.isSome || k == .kwFinally)) fun _ q =>
          bindReply (optReply q (call .finally_clause ctx q)) fun last stop =>
            .hit (caught, last) stop {} := by
  unfold tryHandlers
  rw [eval_seq, handlerHead]
  simp only [eval_opt, eval_ref, bindReply_assoc, bindReply_pure]

theorem run_incremental_try_statement (d : Nat) (on : extra .try_statement = true) :
    run (incremental extra) src (d + 1) .try_statement ctx pos =
      markReply .try_statement "try" pos (bindReply (importWord src ctx pos .kwTry)
        fun kw p => tryBody src ctx (run (incremental extra) src d) kw.span.start p) := by
  rw [run, incremental_step (body := tryStatement) on rfl]
  change eval src (run (incremental extra) src d) ctx pos tryStatement = _
  rw [tryStatement, eval_tag, ite_eq_left (by rfl)]
  simp only [eval_importMap, eval_seq, eval_here, eval_importWord (by decide : TokenKind.kwTry ≠ .eof),
    eval_statementBlock, eval_tryHandlers, bindReply_assoc, bindReply_pure]
  rfl

theorem run_incremental_finally_clause (d : Nat) (on : extra .finally_clause = true) :
    run (incremental extra) src (d + 1) .finally_clause ctx pos =
      markReply .finally_clause "finally" pos (bindReply (importWord src ctx pos .kwFinally)
        fun _ p => controlBlock src ctx (run (incremental extra) src d) p) := by
  rw [run, incremental_step (body := finallyClause) on rfl]
  change eval src (run (incremental extra) src d) ctx pos finallyClause = _
  rw [finallyClause, eval_tag, ite_eq_left (by rfl)]
  simp only [eval_map, eval_seq, eval_importWord (by decide : TokenKind.kwFinally ≠ .eof),
    eval_statementBlock, bindReply_assoc, bindReply_pure, control_pure]

end Spec.TypeScript.Full
