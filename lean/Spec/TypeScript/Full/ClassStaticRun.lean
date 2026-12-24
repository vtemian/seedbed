import Spec.TypeScript.Full.ObjectHeadRun
import Spec.TypeScript.Full.ClassElementEval

namespace Spec.TypeScript.Full

open Initial

def staticBodyReply (ctx : Context) (kw : Token) (call : Call Value) : Reply Node :=
  bindReply (cutReply kw.span.stop (call .block (ctx.enter .staticBlock) kw.span.stop))
    fun body p => .hit (Node.inContext ctx ⟨kw.span.start, body.span.stop⟩
      .classStaticBlockDeclaration (.optionalMany none (.child body .nil))) p {}

def staticHead (src : Source) (ctx : Context) (kw : Token) (call : Call Value) : Reply Node :=
  match scan src kw.span.stop .normal ctx.mode with
  | .error _ => .fail .miss
  | .ok t =>
    if t.kind = .leftBrace then
      if !ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced) then
        .fail (.syntaxError kw.span.start)
      else prependReply {tokens := [kw]} (staticBodyReply ctx kw call)
    else .fail .miss

def staticBlockReply (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error _ => .fail .miss
  | .ok kw =>
    if kw.kind = .kwStatic then markReply .static_block "block" pos (staticHead src ctx kw call)
    else .fail .miss

variable {src : Source} {ctx : Context} {pos : Nat} {extra : Rule → Bool} {call : Call Value}

theorem eval_staticBlock :
    eval src call ctx pos staticBlock = staticBlockReply src ctx pos call := by
  rw [staticBlock, eval_tag, ite_eq_left (by rfl), eval_importMap, eval_seq, eval, eval_seq,
    eval_importToken (by decide), staticBlockReply, importToken]
  cases hs : scan src pos .normal ctx.mode with
  | error => rfl
  | ok kw =>
    by_cases h : kw.kind = .kwStatic
    case neg => simp [h, bindReply, markReply, Failure.speculate]
    simp only [ite_eq_left h, import_bind_hit, eval_importToken (k := .leftBrace) (by decide),
      importToken, staticHead]
    cases scan src kw.span.stop .normal ctx.mode with
    | error => rfl
    | ok t =>
      by_cases ht : t.kind = .leftBrace
      case neg => simp [ht, bindReply, markReply, Failure.speculate, prependReply]
      simp only [ite_eq_left ht, import_bind_hit, prependReply, eval_seq, eval_typeKeyword .kwStatic (by decide),
        hs, ite_eq_left h, eval_cut, eval_within, eval_ref, bindReply_assoc]
      cases (!ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced)) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, import_bind_hit, staticBodyReply]
        cases cutReply kw.span.stop (call .block (ctx.enter .staticBlock) kw.span.stop) <;>
          simp [bindReply, prependReply, Derivation.append]

theorem run_incremental_static_block (d : Nat) (on : extra .static_block = true) :
    run (incremental extra) src (d + 1) .static_block ctx pos =
      staticBlockReply src ctx pos (run (incremental extra) src d) := by
  rw [run, incremental_step (body := staticBlock) on rfl]
  exact eval_staticBlock (call := run (incremental extra) src d)

end Spec.TypeScript.Full
