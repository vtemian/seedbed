import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadWords
import Spec.TypeScript.Full.SignatureTailRun
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def constructSignatureReply (src : Read.Input) (ctx : Context) (pos : Nat)
    (call : Call Value) (kw : Token) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes kw.span.stop .normal with
  | .error _ => .fail .miss
  | .ok t =>
    if signatureAhead t.kind then
      if !ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced) then
        .fail (.syntaxError kw.span.start)
      else markReply .call_signature "construct" pos
        (prependReply {tokens := [kw]}
          (signatureTailReply src ctx kw.span.stop call (Node.signature ctx (some kw))))
    else .fail .miss

def callSignatureReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if signatureAhead t.kind then
      markReply .call_signature "call" pos (signatureTailReply src ctx pos call (Node.signature ctx none))
    else if t.kind = .kwNew then constructSignatureReply src ctx pos call t
    else .fail .miss

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

private theorem signaturePart_eq (label : Alternative .call_signature)
    (head : Body .call_signature (Option Token)) (on : enabled .call_signature label ctx = true) :
    Doc.eval src.entry src.bytes call ctx pos (signaturePart label head) = markReply .call_signature label.val pos
      (bindReply (Doc.eval src.entry src.bytes call ctx pos head) (fun kw q =>
        signatureTailReply src ctx q call (Node.signature ctx kw))) := by
  simp only [signaturePart, Doc.eval_tag, ite_eq_left on, Doc.eval_importMap, Doc.eval_seq, Doc.eval_cut,
    bindReply_assoc, bindReply_pure]
  congr 2
  funext kw q
  exact eval_signatureTail (src := src) (r := .call_signature) (Node.signature ctx kw)

private theorem construct_eq (t : Token) (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos (signaturePart ⟨"construct", by decide⟩ constructStart) =
      if t.kind = .kwNew then constructSignatureReply src ctx pos call t else .fail .miss := by
  rw [signaturePart_eq _ _ (by rfl)]
  have he : TokenKind.kwNew ≠ .eof := by decide
  by_cases key : t.kind = .kwNew
  case neg =>
    simp [constructStart, Doc.eval, tok, hs, key, Failure.speculate, markReply, bindReply]
  have ok : t.kind = .kwNew ∧ t.kind ≠ .eof := ⟨key, fun h => he (key.symm.trans h)⟩
  rw [ite_eq_left key, constructSignatureReply, constructStart, Doc.eval, Doc.eval, Doc.eval, Doc.eval, tok, Doc.eval,
    hs]
  simp only [ite_eq_left ok, eval_signatureStart (src := src)]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
  | error => rfl
  | ok x =>
    dsimp only
    cases signatureAhead x.kind with
    | false => rfl
    | true =>
      simp only [↓reduceIte, Read.eval_typeKeyword (src := src) _ he, hs, ite_eq_left key]
      cases (!ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced)) <;>
        simp [import_bind_hit, Derivation.append] <;> rfl

theorem eval_callSignature :
    Doc.eval src.entry src.bytes call ctx pos callSignature = callSignatureReply src ctx pos call := by
  rw [callSignature, Doc.eval_choice, signaturePart_eq _ _ (by rfl), callStart, Doc.eval, eval_signatureStart (src := src),
    callSignatureReply]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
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
    Read.run (incremental extra) src (d + 1) .call_signature ctx pos =
      callSignatureReply src ctx pos (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := callSignature) on rfl (by decide), Read.eval]
  exact eval_callSignature (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
