import Spec.TypeScript.Full.SignatureTailRun
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def constructSignatureReply (src : Source) (ctx : Context) (pos : Nat)
    (call : Call Value) (kw : Token) : Reply Node :=
  match scan src kw.span.stop .normal ctx.mode with
  | .error _ => .fail .miss
  | .ok t =>
    if signatureAhead t.kind then
      if !ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced) then
        .fail (.syntaxError kw.span.start)
      else markReply .call_signature "construct" pos
        (prependReply {tokens := [kw]}
          (signatureTailReply src ctx kw.span.stop call (Node.signature ctx (some kw))))
    else .fail .miss

def callSignatureReply (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if signatureAhead t.kind then
      markReply .call_signature "call" pos (signatureTailReply src ctx pos call (Node.signature ctx none))
    else if t.kind = .kwNew then constructSignatureReply src ctx pos call t
    else .fail .miss

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

private theorem signaturePart_eq (label : Alternative .call_signature)
    (head : Body .call_signature (Option Token)) (on : enabled .call_signature label ctx = true) :
    eval src call ctx pos (signaturePart label head) = markReply .call_signature label.val pos
      (bindReply (eval src call ctx pos head) (fun kw q =>
        signatureTailReply src ctx q call (Node.signature ctx kw))) := by
  simp only [signaturePart, eval_tag, ite_eq_left on, eval_importMap, eval_seq, eval_cut,
    bindReply_assoc, bindReply_pure]
  congr 2
  funext kw q
  exact eval_signatureTail (r := .call_signature) (Node.signature ctx kw)

private theorem construct_eq (t : Token) (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src call ctx pos (signaturePart ⟨"construct", by decide⟩ constructStart) =
      if t.kind = .kwNew then constructSignatureReply src ctx pos call t else .fail .miss := by
  rw [signaturePart_eq _ _ (by rfl)]
  have he : TokenKind.kwNew ≠ .eof := by decide
  by_cases key : t.kind = .kwNew
  case neg =>
    simp [constructStart, eval, tok, hs, key, Failure.speculate, markReply, bindReply]
  have ok : t.kind = .kwNew ∧ t.kind ≠ .eof := ⟨key, fun h => he (key.symm.trans h)⟩
  rw [ite_eq_left key, constructSignatureReply, constructStart, eval, eval, eval, eval, tok, eval,
    hs]
  simp only [ite_eq_left ok, eval_signatureStart]
  cases scan src t.span.stop .normal ctx.mode with
  | error => rfl
  | ok x =>
    dsimp only
    cases signatureAhead x.kind with
    | false => rfl
    | true =>
      simp only [↓reduceIte, eval_typeKeyword _ he, hs, ite_eq_left key]
      cases (!ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced)) <;>
        simp [import_bind_hit, Derivation.append] <;> rfl

theorem eval_callSignature :
    eval src call ctx pos callSignature = callSignatureReply src ctx pos call := by
  rw [callSignature, eval_choice, signaturePart_eq _ _ (by rfl), callStart, eval, eval_signatureStart,
    callSignatureReply]
  cases hs : scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    dsimp only
    cases signatureAhead t.kind with
    | false => exact construct_eq t hs
    | true =>
      simp only [↓reduceIte, bindReply_pure]
      have nonmiss := signatureTailReply_committed (src := src) (pos := pos) (call := call)
        (ctx := ctx) (Node.signature ctx none)
      cases h : signatureTailReply src ctx pos call (Node.signature ctx none) with
      | hit => rfl
      | fail why => cases why <;> first | rfl | exact False.elim (nonmiss h)

theorem run_incremental_call_signature (d : Nat) (on : extra .call_signature = true) :
    run (incremental extra) src (d + 1) .call_signature ctx pos =
      callSignatureReply src ctx pos (run (incremental extra) src d) := by
  rw [run, incremental_step (body := callSignature) on rfl]
  exact eval_callSignature (call := run (incremental extra) src d)

end Spec.TypeScript.Full
