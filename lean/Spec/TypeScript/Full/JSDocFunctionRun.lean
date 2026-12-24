import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadWords
import Spec.TypeScript.Full.JSDocFunctionEval
import Spec.TypeScript.Full.SignatureReturnRun
import Spec.TypeScript.Full.TypeKeywordEval

namespace Spec.TypeScript.Full

open Initial

def Node.jsdocReference (ctx : Context) (span : Span) : Node :=
  Node.reference ctx (Node.inContext ctx span .identifier (.derived .nil)) none span.stop

def Node.jsdocSignature (ctx : Context) (span : Span) (items : Items Node)
    (result : Option Node) : Node :=
  Node.inContext ctx span .jSDocFunctionType (.many items (.optional result (.derived .nil)))

def jsdocReturn (ctx : Context) (pos : Nat) (kw : Token) (params : Delimited)
    (stop : Nat) (body : Derivation) (child : Reply Node) : Reply Node :=
  match optReply stop child with
  | .fail why => .fail why
  | .hit value last rest =>
    .hit (Node.jsdocSignature ctx ⟨kw.span.start, last⟩ params.items value) last
      ⟨kw :: (body.tokens ++ rest.tokens),
        ⟨.jsdoc_function_type, "signature", pos, last⟩ :: (body.marks ++ rest.marks)⟩

def jsdocSignatureReply (src : Read.Input) (ctx : Context) (pos : Nat) (kw : Token)
    (call : Call Value) : Reply Node :=
  match cutReply kw.span.stop (call .jsdoc_parameters ctx kw.span.stop) with
  | .fail why => .fail why
  | .hit params stop body =>
    jsdocReturn ctx pos kw params stop body
      (returnAfterReply src ctx stop .colon (call .signature_return ctx stop))

def jsdocParens (src : Read.Input) (ctx : Context) (pos : Nat) : Bool :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => false
  | .ok t => t.kind == .leftParen

def jsdocFunctionReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok kw =>
    if kw.kind = .kwFunction then
      if jsdocParens src ctx kw.span.stop then
        if !ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced) then
          .fail (.syntaxError kw.span.start)
        else jsdocSignatureReply src ctx pos kw call
      else .hit (Node.jsdocReference ctx kw.span) kw.span.stop
        ⟨[kw], [⟨.jsdoc_function_type, "reference", pos, kw.span.stop⟩]⟩
    else .fail .miss

variable {src : Read.Input} {ctx : Context} {pos : Nat} {call : Call Value}
  {kw t : Token} {extra : Rule → Bool}

private theorem signature (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok kw) (hk : kw.kind = .kwFunction)
    (hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes kw.span.stop .normal = .ok t) (hl : t.kind = .leftParen)
    (clean : (!ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced)) = false) :
    Doc.eval src.entry src.bytes call ctx pos jsdocFunctionType = jsdocSignatureReply src ctx pos kw call := by
  have head : Doc.eval src.entry src.bytes call ctx pos jsdocFunctionHead = .hit kw kw.span.stop {tokens := [kw]} := by
    rw [jsdocFunctionHead, Doc.eval, Doc.eval]
    have test : Doc.eval (owner := .jsdoc_function_type) src.entry src.bytes call ctx pos
        (.look (.seq (tok .kwFunction) (tok .leftParen))) = .hit () pos {} := by
      simp [tok, Doc.eval, hs, hk, hn, hl]
    rw [test]
    dsimp only
    rw [Read.eval_typeKeyword (src := src) .kwFunction (by decide), hs]
    simp only [ite_eq_left hk, clean, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [jsdocFunctionType, Doc.eval_choice, jsdocFunctionSignature, Doc.eval_tag, ite_eq_left (by rfl),
    Doc.eval_mapWithContext, Doc.eval, head, jsdocSignatureReply]
  dsimp only
  rw [Doc.eval_cut, Doc.eval, Doc.eval_ref]
  cases call .jsdoc_parameters ctx kw.span.stop with
  | fail why => cases why <;> rfl
  | hit ps q tr =>
    simp only [Doc.eval_seq, Doc.eval_opt, eval_returnAfterReply (src := src), Doc.eval_here, jsdocReturn, cutReply]
    cases reply : returnAfterReply src ctx q .colon (call .signature_return ctx q) with
    | fail why => cases why <;> simp [optReply, bindReply, choiceReply, markReply,
        Node.jsdocSignature, Derivation.append]
    | hit => simp [optReply, bindReply, choiceReply, markReply, Node.jsdocSignature,
        Derivation.append]

theorem eval_jsdocFunctionType :
    Doc.eval src.entry src.bytes call ctx pos jsdocFunctionType = jsdocFunctionReply src ctx pos call := by
  rw [jsdocFunctionReply]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error =>
    simp [jsdocFunctionType, jsdocFunctionSignature, jsdocFunctionReference, jsdocFunctionHead,
      tok, Form.mapWithContext, Doc.eval, hs, Failure.speculate]
    rfl
  | ok kw =>
    by_cases hk : kw.kind = .kwFunction
    case neg =>
      simp [jsdocFunctionType, jsdocFunctionSignature, jsdocFunctionReference, jsdocFunctionHead,
        tok, Form.mapWithContext, Doc.eval, hs, hk, Failure.speculate]
    simp only [ite_eq_left hk]
    cases look : jsdocParens src ctx kw.span.stop with
    | false =>
      apply jsdocFunctionType_reference hs hk
      intro next hn hnkind
      simp [jsdocParens, hn, hnkind] at look
    | true =>
      unfold jsdocParens at look
      cases hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes kw.span.stop .normal with
      | error => simp [hn] at look
      | ok next =>
        have hl : next.kind = .leftParen := by simpa [hn] using look
        cases clean : (!ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced)) with
        | false => exact signature hs hk hn hl clean
        | true =>
          have strict : ctx.flags.typeProbe = false := by
            cases ht : ctx.flags.typeProbe <;> simp [ht] at clean ⊢
          have esc : (kw.flags.fixed || kw.flags.braced) = true := by
            simpa [strict] using clean
          exact jsdocFunctionType_escape strict hs hk esc hn hl

theorem run_incremental_jsdoc_function_type (d : Nat) (on : extra .jsdoc_function_type = true) :
    Read.run (incremental extra) src (d + 1) .jsdoc_function_type ctx pos =
      jsdocFunctionReply src ctx pos (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := jsdocFunctionType) on rfl (by decide), Read.eval]
  exact eval_jsdocFunctionType (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
