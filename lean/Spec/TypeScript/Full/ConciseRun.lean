import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Combinators
import Spec.TypeScript.EvalPeek
import Spec.TypeScript.EvalScope
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def conciseBlockContext (ctx : Context) : Context :=
  ctx.enter (.functionBody (if ctx.flags.awaitContext then .asyncFunction else .ordinary))

def conciseReply (src : Read.Input) (call : Call Value) (ctx : Context) (pos : Nat) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .leftBrace then
      markReply .concise_body "block" pos (call .block (conciseBlockContext ctx) pos)
    else markReply .concise_body "expression" pos (call .assignment_expression ctx pos)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {t : Token}
  {extra : Rule → Bool}

private theorem eval_block_committed (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (brace : t.kind = .leftBrace) : Doc.eval src.entry src.bytes call ctx pos block ≠ .fail .miss := by
  have ne : t.kind ≠ .eof := by rw [brace]; decide
  dsimp only [block]
  rw [Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext, Doc.eval,
    Form.delimited, Doc.eval, Doc.eval, tok, Doc.eval, hs]
  simp only [ite_eq_left (And.intro brace ne)]
  rw [Doc.eval, Doc.eval_cut]
  cases Doc.eval (owner := .block) src.entry src.bytes call ctx t.span.stop
      (.seq (.peek .normal) (.ref .statement_list)) with
  | fail why => cases why <;> simp [cutReply, markReply]
  | hit _ q =>
    dsimp only [cutReply]
    rw [Doc.eval_cut]
    cases Doc.eval (owner := .block) src.entry src.bytes call ctx q (requiredRight .rightBrace) with
    | fail why => cases why <;> simp [cutReply, markReply]
    | hit _ stop =>
      simp only [cutReply, Doc.eval]
      cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal with
      | error => simp [markReply]
      | ok next =>
        by_cases eq : next.kind = .equal <;> simp [eq, markReply]

theorem incremental_block_committed (d : Nat) (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (brace : t.kind = .leftBrace) :
    Read.run (incremental extra) src d .block ctx pos ≠ .fail .miss := by
  cases d with
  | zero => simp [Read.run]
  | succ d =>
    cases enabled : extra .block with
    | false => rw [Read.incremental_pending rfl enabled]; simp
    | true =>
      rw [Read.incremental_step (body := block) enabled rfl (by decide), Read.eval]
      exact eval_block_committed (src := src) hs brace

private theorem eval_arrowBlock (commit : ∀ kind, call .block
    (ctx.enter (.functionBody kind)) pos ≠ .fail .miss) :
    Doc.eval src.entry src.bytes call ctx pos arrowBlock = call .block (conciseBlockContext ctx) pos := by
  cases active : ctx.flags.awaitContext with
  | false => simp [arrowBlock, conciseBlockContext, Doc.eval, active]
  | true =>
    simp only [arrowBlock, conciseBlockContext, Doc.eval, active, ↓reduceIte]
    cases h : call .block (ctx.enter (.functionBody .asyncFunction)) pos with
    | hit => rfl
    | fail why =>
      cases why
      case miss => exact False.elim (commit .asyncFunction h)
      all_goals rfl

theorem eval_conciseReply
    (commit : ∀ token, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok token → token.kind = .leftBrace →
      ∀ kind, call .block (ctx.enter (.functionBody kind)) pos ≠ .fail .miss) :
    Doc.eval src.entry src.bytes call ctx pos conciseBody = conciseReply src call ctx pos := by
  rw [conciseBody, Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_tag,
    ite_eq_left (by rfl), Doc.eval_ref, Doc.eval, Doc.eval, nextKind, conciseReply]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [Doc.eval, hs, markReply, choiceReply]
  | ok token =>
    rw [Doc.peek_guard _ hs]
    by_cases brace : token.kind = .leftBrace
    case neg => simp [brace, markReply, choiceReply]
    have committed := commit token hs brace
    simp only [beq_iff_eq, ite_eq_left brace]
    rw [Doc.eval_cut, eval_arrowBlock (src := src) committed]
    cases h : call .block (conciseBlockContext ctx) pos with
    | hit => rfl
    | fail why =>
      cases why
      case miss => exact False.elim (committed
        (if ctx.flags.awaitContext then .asyncFunction else .ordinary) h)
      all_goals rfl

theorem run_incremental_concise_body (d : Nat) (on : extra .concise_body = true) :
    Read.run (incremental extra) src (d + 1) .concise_body ctx pos =
      conciseReply src (Read.run (incremental extra) src d) ctx pos := by
  rw [Read.incremental_step (body := conciseBody) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos conciseBody = _
  apply eval_conciseReply (src := src)
  intro token hs brace kind
  exact incremental_block_committed (ctx := ctx.enter (.functionBody kind)) d hs brace

end Spec.TypeScript.Full
