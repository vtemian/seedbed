import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadWords
import Spec.TypeScript.Full.ObjectHeadRun
import Spec.TypeScript.Full.ClassElementEval

namespace Spec.TypeScript.Full

open Initial

def staticBodyReply (ctx : Context) (kw : Token) (call : Call Value) : Reply Node :=
  bindReply (cutReply kw.span.stop (call .block (ctx.enter .staticBlock) kw.span.stop))
    fun body p => .hit (Node.inContext ctx ⟨kw.span.start, body.span.stop⟩
      .classStaticBlockDeclaration (.optionalMany none (.child body .nil))) p {}

def staticHead (src : Read.Input) (ctx : Context) (kw : Token) (call : Call Value) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes kw.span.stop .normal with
  | .error _ => .fail .miss
  | .ok t =>
    if t.kind = .leftBrace then
      if !ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced) then
        .fail (.syntaxError kw.span.start)
      else prependReply {tokens := [kw]} (staticBodyReply ctx kw call)
    else .fail .miss

def staticBlockReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => .fail .miss
  | .ok kw =>
    if kw.kind = .kwStatic then markReply .static_block "block" pos (staticHead src ctx kw call)
    else .fail .miss

variable {src : Read.Input} {ctx : Context} {pos : Nat} {extra : Rule → Bool} {call : Call Value}

theorem eval_staticBlock :
    Doc.eval src.entry src.bytes call ctx pos staticBlock = staticBlockReply src ctx pos call := by
  rw [staticBlock, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_importMap, Doc.eval_seq, Doc.eval, Doc.eval_seq,
    eval_importToken (src := src) (by decide), staticBlockReply, importToken]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok kw =>
    by_cases h : kw.kind = .kwStatic
    case neg => simp [h, bindReply, markReply, Failure.speculate]
    simp only [ite_eq_left h, import_bind_hit, eval_importToken (src := src) (k := .leftBrace) (by decide),
      importToken, staticHead]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes kw.span.stop .normal with
    | error => rfl
    | ok t =>
      by_cases ht : t.kind = .leftBrace
      case neg => simp [ht, bindReply, markReply, Failure.speculate, prependReply]
      simp only [ite_eq_left ht, import_bind_hit, prependReply, Doc.eval_seq, Read.eval_typeKeyword (src := src) .kwStatic (by decide),
        hs, ite_eq_left h, Doc.eval_cut, Doc.eval_within, Doc.eval_ref, bindReply_assoc]
      cases (!ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced)) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, import_bind_hit, staticBodyReply]
        cases cutReply kw.span.stop (call .block (ctx.enter .staticBlock) kw.span.stop) <;>
          simp [bindReply, prependReply, Derivation.append]

theorem run_incremental_static_block (d : Nat) (on : extra .static_block = true) :
    Read.run (incremental extra) src (d + 1) .static_block ctx pos =
      staticBlockReply src ctx pos (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := staticBlock) on rfl (by decide), Read.eval]
  exact eval_staticBlock (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
