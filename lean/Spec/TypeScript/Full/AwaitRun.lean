import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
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

def awaitReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .kwAwait then
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
      | .error e => .fail (.lexical e)
      | .ok next =>
        if ctx.flags.awaitContext || sameLineOperand next then
          keywordResult ctx .await_expression "operand" .awaitExpression (fun n => .child n .nil)
            pos t (call .unary_expression (ctx.enter (.jsx .unary)) t.span.stop)
        else .fail .miss
    else .fail .miss

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem keywordResult_choice {r : Rule} {label : String} {kind : Kind}
    {fields : Node → Fields Node kind.layout} {t : Token} (child rest : Reply Node) :
    choiceReply (keywordResult ctx r label kind fields pos t child) rest =
      keywordResult ctx r label kind fields pos t child := by
  cases child with
  | fail why => cases why <;> rfl
  | hit => rfl

theorem eval_awaitReply :
    Doc.eval src.entry src.bytes call ctx pos awaitExpression = awaitReply src ctx pos call := by
  rw [awaitExpression, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext, Doc.eval, awaitReply]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [awaitHead, tok, Doc.eval, hs, markReply]
  | ok t =>
    by_cases hk : t.kind = .kwAwait
    case neg => simp [awaitHead, tok, Doc.eval, hs, hk, markReply]
    simp only [ite_eq_left hk]
    cases hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
    | error => simp [awaitHead, tok, Doc.eval, hs, hk, hn, markReply]
    | ok next =>
      dsimp only
      cases hg : ctx.flags.awaitContext || sameLineOperand next with
      | false => rw [awaitHead_miss hs hk hn hg]; rfl
      | true =>
        rw [awaitHead_hit.mpr ⟨hs, hk, ⟨next, hn, hg⟩, rfl, rfl⟩]
        simp only [Doc.eval_cut, unaryOperand, Doc.eval_within, Doc.eval_ref, keywordResult, ↓reduceIte]
        cases cutReply t.span.stop
          (call .unary_expression (ctx.enter (.jsx .unary)) t.span.stop) <;> rfl

theorem run_incremental_await_expression (d : Nat) (on : extra .await_expression = true) :
    Read.run (incremental extra) src (d + 1) .await_expression ctx pos =
      awaitReply src ctx pos (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := awaitExpression) on rfl (by decide), Read.eval]
  exact eval_awaitReply (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
