import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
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

def tryAfterCatch (src : Read.Input) (ctx : Context) (call : Call Value) (start : Nat)
    (body : Node) (caught : Option Node) (pos : Nat) : Reply Node :=
  bindReply (controlCheck src ctx pos (fun k => caught.isSome || k == .kwFinally))
    fun _ q => tryFinal ctx call start body caught q

def tryCatch (src : Read.Input) (ctx : Context) (call : Call Value) (start : Nat) (body : Node)
    (pos : Nat) : Reply Node :=
  bindReply (optReply pos (call .catch_clause ctx pos)) (tryAfterCatch src ctx call start body)

def tryBody (src : Read.Input) (ctx : Context) (call : Call Value) (start pos : Nat) : Reply Node :=
  bindReply (controlBlock src ctx call pos) (tryCatch src ctx call start)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos start : Nat}
  {extra : Rule → Bool}

private theorem handlerHead :
    Doc.eval (owner := .try_statement) src.entry src.bytes call ctx pos
      (.map Prod.fst (.validate (fun _ (caught, t) =>
        if caught.isSome || t.kind == .kwFinally then none else some t.span.start)
        (.seq (opt (.ref .catch_clause)) (.peek .normal)))) =
      bindReply (optReply pos (call .catch_clause ctx pos)) fun caught p =>
        bindReply (controlCheck src ctx p (fun k => caught.isSome || k == .kwFinally))
          fun _ q => .hit caught q {} := by
  rw [Doc.eval, Doc.eval, Doc.eval, Doc.eval_opt, Doc.eval_ref]
  cases optReply pos (call .catch_clause ctx pos) with
  | fail => rfl
  | hit caught p tr =>
    simp only [Doc.eval, controlCheck, import_bind_hit]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p .normal with
    | error => rfl
    | ok t =>
      cases h : (caught.isSome || t.kind == .kwFinally) <;>
        simp [h, bindReply, prependReply, Derivation.append]

private theorem eval_tryHandlers :
    Doc.eval src.entry src.bytes call ctx pos tryHandlers =
      bindReply (optReply pos (call .catch_clause ctx pos)) fun caught p =>
        bindReply (controlCheck src ctx p (fun k => caught.isSome || k == .kwFinally)) fun _ q =>
          bindReply (optReply q (call .finally_clause ctx q)) fun last stop =>
            .hit (caught, last) stop {} := by
  unfold tryHandlers
  rw [Doc.eval_seq, handlerHead]
  simp only [Doc.eval_opt, Doc.eval_ref, bindReply_assoc, bindReply_pure]

theorem run_incremental_try_statement (d : Nat) (on : extra .try_statement = true) :
    Read.run (incremental extra) src (d + 1) .try_statement ctx pos =
      markReply .try_statement "try" pos (bindReply (importWord src ctx pos .kwTry)
        fun kw p => tryBody src ctx (Read.run (incremental extra) src d) kw.span.start p) := by
  rw [Read.incremental_step (body := tryStatement) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos tryStatement = _
  rw [tryStatement, Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [Doc.eval_importMap, Doc.eval_seq, Doc.eval_here, eval_importWord (src := src) (by decide : TokenKind.kwTry ≠ .eof),
    eval_statementBlock (src := src), eval_tryHandlers (src := src), bindReply_assoc, bindReply_pure]
  rfl

theorem run_incremental_finally_clause (d : Nat) (on : extra .finally_clause = true) :
    Read.run (incremental extra) src (d + 1) .finally_clause ctx pos =
      markReply .finally_clause "finally" pos (bindReply (importWord src ctx pos .kwFinally)
        fun _ p => controlBlock src ctx (Read.run (incremental extra) src d) p) := by
  rw [Read.incremental_step (body := finallyClause) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos finallyClause = _
  rw [finallyClause, Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [Doc.eval_map, Doc.eval_seq, eval_importWord (src := src) (by decide : TokenKind.kwFinally ≠ .eof),
    eval_statementBlock (src := src), bindReply_assoc, bindReply_pure, control_pure]

end Spec.TypeScript.Full
