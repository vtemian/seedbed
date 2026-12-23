import Spec.TypeScript.Full.TypeAliasEval
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def aliasFallback (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  markReply .type_alias_body "type" pos (call .type ctx pos)

def typeAliasBodyReply (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .kwIntrinsic then
      match scan src t.span.stop .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok next =>
        if next.kind = .dot then aliasFallback ctx pos call
        else if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
          .fail (.syntaxError t.span.start)
        else .hit (Node.inContext ctx t.span .intrinsicKeyword .nil) t.span.stop
          ⟨[t], [⟨.type_alias_body, "intrinsic", pos, t.span.stop⟩]⟩
    else aliasFallback ctx pos call

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem eval_typeAliasBody :
    eval src call ctx pos typeAliasBody = typeAliasBodyReply src ctx pos call := by
  dsimp only [typeAliasBody, typeAliasBodyReply]
  rw [eval_choice, eval_tag, ite_eq_left (by rfl), eval_ref]
  cases hs : scan src pos .normal ctx.mode with
  | error =>
    rw [typeKeywordLeaf, eval_tag, ite_eq_left (by rfl)]
    simp [Form.mapWithContext, eval, tok, hs, markReply, choiceReply]
  | ok t =>
    rw [typeKeywordLeaf_result _ ⟨rfl, by decide⟩ hs]
    by_cases key : t.kind = .kwIntrinsic
    case neg => simp [key, choiceReply, aliasFallback]
    cases hn : scan src t.span.stop .normal ctx.mode with
    | error => simp [key, Leaf.keywordReply, hn, choiceReply]
    | ok x =>
      by_cases dot : x.kind = .dot
      · simp [key, dot, Leaf.keywordReply, hn, choiceReply, aliasFallback]
      cases he : (!ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced)) <;>
        simp only [key, Leaf.keywordReply, hn, he, dot, ↓reduceIte, Bool.false_eq_true] <;> rfl

theorem run_incremental_type_alias_body (d : Nat) (on : extra .type_alias_body = true) :
    run (incremental extra) src (d + 1) .type_alias_body ctx pos =
      typeAliasBodyReply src ctx pos (run (incremental extra) src d) := by
  rw [run, incremental_step (body := typeAliasBody) on rfl]
  exact eval_typeAliasBody (call := run (incremental extra) src d)

end Spec.TypeScript.Full
