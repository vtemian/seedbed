import Spec.TypeScript.Full.AwaitEval
import Spec.TypeScript.Full.Incremental
import Spec.TypeScript.EvalScope

namespace Spec.TypeScript.Full

open Initial

def keywordResult (ctx : Context) (r : Rule) (label : String) (kind : Kind)
    (fields : Node → Fields Node kind.layout) (pos : Nat) (t : Token) (child : Reply Node) :
    Reply Node :=
  match cutReply t.span.stop child with
  | .fail why => .fail why
  | .hit operand stop tr =>
    .hit (Node.inContext ctx ⟨t.span.start, operand.span.stop⟩ kind (fields operand)) stop
      ⟨t :: tr.tokens, ⟨r, label, pos, stop⟩ :: tr.marks⟩

def awaitReply (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .kwAwait then
      match scan src t.span.stop .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok next =>
        if ctx.flags.awaitContext || sameLineOperand next then
          keywordResult ctx .await_expression "operand" .awaitExpression (fun n => .child n .nil)
            pos t (call .unary_expression (ctx.enter (.jsx .unary)) t.span.stop)
        else .fail .miss
    else .fail .miss

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem keywordResult_choice {r : Rule} {label : String} {kind : Kind}
    {fields : Node → Fields Node kind.layout} {t : Token} (child rest : Reply Node) :
    choiceReply (keywordResult ctx r label kind fields pos t child) rest =
      keywordResult ctx r label kind fields pos t child := by
  cases child with
  | fail why => cases why <;> rfl
  | hit => rfl

theorem eval_awaitReply :
    eval src call ctx pos awaitExpression = awaitReply src ctx pos call := by
  rw [awaitExpression, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval, awaitReply]
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [awaitHead, tok, eval, hs, markReply]
  | ok t =>
    by_cases hk : t.kind = .kwAwait
    case neg => simp [awaitHead, tok, eval, hs, hk, markReply]
    simp only [ite_eq_left hk]
    cases hn : scan src t.span.stop .normal ctx.mode with
    | error => simp [awaitHead, tok, eval, hs, hk, hn, markReply]
    | ok next =>
      dsimp only
      cases hg : ctx.flags.awaitContext || sameLineOperand next with
      | false => rw [awaitHead_miss hs hk hn hg]; rfl
      | true =>
        rw [awaitHead_hit.mpr ⟨hs, hk, ⟨next, hn, hg⟩, rfl, rfl⟩]
        simp only [eval_cut, unaryOperand, eval_within, eval_ref, keywordResult, ↓reduceIte]
        cases cutReply t.span.stop
          (call .unary_expression (ctx.enter (.jsx .unary)) t.span.stop) <;> rfl

theorem run_incremental_await_expression (d : Nat) (on : extra .await_expression = true) :
    run (incremental extra) src (d + 1) .await_expression ctx pos =
      awaitReply src ctx pos (run (incremental extra) src d) := by
  rw [run, incremental_step (body := awaitExpression) on rfl]
  exact eval_awaitReply (call := run (incremental extra) src d)

end Spec.TypeScript.Full
