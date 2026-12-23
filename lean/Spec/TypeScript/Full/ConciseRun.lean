import Spec.TypeScript.Combinators
import Spec.TypeScript.EvalPeek
import Spec.TypeScript.EvalScope
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def conciseBlockContext (ctx : Context) : Context :=
  ctx.enter (.functionBody (if ctx.flags.awaitContext then .asyncFunction else .ordinary))

def conciseReply (src : Source) (call : Call Value) (ctx : Context) (pos : Nat) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .leftBrace then
      markReply .concise_body "block" pos (call .block (conciseBlockContext ctx) pos)
    else markReply .concise_body "expression" pos (call .assignment_expression ctx pos)

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {t : Token}
  {extra : Rule → Bool}

private theorem eval_block_committed (hs : scan src pos .normal ctx.mode = .ok t)
    (brace : t.kind = .leftBrace) : eval src call ctx pos block ≠ .fail .miss := by
  have ne : t.kind ≠ .eof := by rw [brace]; decide
  dsimp only [block]
  rw [eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval,
    Form.delimited, eval, eval, tok, eval, hs]
  simp only [ite_eq_left (And.intro brace ne)]
  rw [eval, eval_cut]
  cases eval (owner := .block) src call ctx t.span.stop
      (.seq (.peek .normal) (.ref .statement_list)) with
  | fail why => cases why <;> simp [cutReply, markReply]
  | hit _ q =>
    dsimp only [cutReply]
    rw [eval_cut]
    cases eval (owner := .block) src call ctx q (requiredRight .rightBrace) with
    | fail why => cases why <;> simp [cutReply, markReply]
    | hit _ stop =>
      simp only [cutReply, eval]
      cases scan src stop .normal ctx.mode with
      | error => simp [markReply]
      | ok next =>
        by_cases eq : next.kind = .equal <;> simp [eq, markReply]

theorem incremental_block_committed (d : Nat) (hs : scan src pos .normal ctx.mode = .ok t)
    (brace : t.kind = .leftBrace) :
    run (incremental extra) src d .block ctx pos ≠ .fail .miss := by
  cases d with
  | zero => simp [run]
  | succ d =>
    cases enabled : extra .block with
    | false => rw [run, incremental_pending rfl enabled]; simp
    | true =>
      rw [run, incremental_step (body := block) enabled rfl]
      exact eval_block_committed hs brace

private theorem eval_arrowBlock (commit : ∀ kind, call .block
    (ctx.enter (.functionBody kind)) pos ≠ .fail .miss) :
    eval src call ctx pos arrowBlock = call .block (conciseBlockContext ctx) pos := by
  cases active : ctx.flags.awaitContext with
  | false => simp [arrowBlock, conciseBlockContext, eval, active]
  | true =>
    simp only [arrowBlock, conciseBlockContext, eval, active, ↓reduceIte]
    cases h : call .block (ctx.enter (.functionBody .asyncFunction)) pos with
    | hit => rfl
    | fail why =>
      cases why
      case miss => exact False.elim (commit .asyncFunction h)
      all_goals rfl

theorem eval_conciseReply
    (commit : ∀ token, scan src pos .normal ctx.mode = .ok token → token.kind = .leftBrace →
      ∀ kind, call .block (ctx.enter (.functionBody kind)) pos ≠ .fail .miss) :
    eval src call ctx pos conciseBody = conciseReply src call ctx pos := by
  rw [conciseBody, eval_choice, eval_tag, ite_eq_left (by rfl), eval_tag,
    ite_eq_left (by rfl), eval_ref, eval, eval, nextKind, conciseReply]
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [eval, hs, markReply, choiceReply]
  | ok token =>
    rw [peek_guard _ hs]
    by_cases brace : token.kind = .leftBrace
    case neg => simp [brace, markReply, choiceReply]
    have committed := commit token hs brace
    simp only [beq_iff_eq, ite_eq_left brace]
    rw [eval_cut, eval_arrowBlock committed]
    cases h : call .block (conciseBlockContext ctx) pos with
    | hit => rfl
    | fail why =>
      cases why
      case miss => exact False.elim (committed
        (if ctx.flags.awaitContext then .asyncFunction else .ordinary) h)
      all_goals rfl

theorem run_incremental_concise_body (d : Nat) (on : extra .concise_body = true) :
    run (incremental extra) src (d + 1) .concise_body ctx pos =
      conciseReply src (run (incremental extra) src d) ctx pos := by
  rw [run, incremental_step (body := conciseBody) on rfl]
  change eval src (run (incremental extra) src d) ctx pos conciseBody = _
  apply eval_conciseReply
  intro token hs brace kind
  exact incremental_block_committed (ctx := ctx.enter (.functionBody kind)) d hs brace

end Spec.TypeScript.Full
