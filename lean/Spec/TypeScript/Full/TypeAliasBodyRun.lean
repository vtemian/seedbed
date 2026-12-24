import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadWords
import Spec.TypeScript.Full.TypeAliasEval
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def aliasFallback (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  markReply .type_alias_body "type" pos (call .type ctx pos)

def typeAliasBodyReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .kwIntrinsic then
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
      | .error e => .fail (.lexical e)
      | .ok next =>
        if next.kind = .dot then aliasFallback ctx pos call
        else if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
          .fail (.syntaxError t.span.start)
        else .hit (Node.inContext ctx t.span .intrinsicKeyword .nil) t.span.stop
          ⟨[t], [⟨.type_alias_body, "intrinsic", pos, t.span.stop⟩]⟩
    else aliasFallback ctx pos call

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem eval_typeAliasBody :
    Doc.eval src.entry src.bytes call ctx pos typeAliasBody = typeAliasBodyReply src ctx pos call := by
  dsimp only [typeAliasBody, typeAliasBodyReply]
  rw [Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error =>
    rw [typeKeywordLeaf, Doc.eval_tag, ite_eq_left (by rfl)]
    simp [Form.mapWithContext, Doc.eval, tok, hs, markReply, choiceReply]
  | ok t =>
    rw [Read.typeKeywordLeaf_result _ ⟨rfl, by decide⟩ hs]
    by_cases key : t.kind = .kwIntrinsic
    case neg => simp [key, choiceReply, aliasFallback]
    cases hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
    | error => simp [key, Read.keywordReply, hn, choiceReply]
    | ok x =>
      by_cases dot : x.kind = .dot
      · simp [key, dot, Read.keywordReply, hn, choiceReply, aliasFallback]
      cases he : (!ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced)) <;>
        simp only [key, Read.keywordReply, hn, he, dot, ↓reduceIte, Bool.false_eq_true] <;> rfl

theorem run_incremental_type_alias_body (d : Nat) (on : extra .type_alias_body = true) :
    Read.run (incremental extra) src (d + 1) .type_alias_body ctx pos =
      typeAliasBodyReply src ctx pos (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := typeAliasBody) on rfl (by decide), Read.eval]
  exact eval_typeAliasBody (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
