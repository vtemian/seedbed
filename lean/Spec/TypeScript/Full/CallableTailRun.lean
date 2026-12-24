import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.AnnotationRun
import Spec.TypeScript.Full.ConstructorTypeEval
import Spec.TypeScript.EvalScope

namespace Spec.TypeScript.Full

open Initial

def callableParametersReply (src : Read.Input) (ctx : Context) (pos : Nat)
    (afterPrefix : Bool) (call : Call Value) : Reply Delimited :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .leftParen then call .parameter_list (ctx.enter (.parameters .ordinary)) pos
    else if afterPrefix && ctx.flags.typeProbe then
      .hit ⟨⟨pos, pos⟩, ⟨⟨pos, pos⟩, [], false⟩⟩ pos {}
    else .fail (.syntaxError t.span.start)

def callableProbeOperand (src : Read.Input) (ctx : Context) (pos : Nat)
    (call : Call Value) : Reply Node :=
  let target := ctx.enter .signatureReturn
  typeOperandReply src target pos (call .type_or_predicate target pos)

def callableProbeTarget (src : Read.Input) (ctx : Context) (pos : Nat) (t : Token)
    (call : Call Value) : Reply Node :=
  if t.kind = .arrow then
    prependReply {tokens := [t]} (callableProbeOperand src ctx t.span.stop call)
  else callableProbeOperand src ctx pos call

def callableResultReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if ctx.flags.typeProbe then cutReply pos (callableProbeTarget src ctx pos t call)
    else if t.kind = .arrow then call .signature_return ctx pos
    else .fail (.syntaxError t.span.start)

def callableTailReply (src : Read.Input) (ctx : Context) (pos : Nat)
    (afterPrefix : Bool) (call : Call Value) : Reply (Delimited × Node) :=
  bindReply (callableParametersReply src ctx pos afterPrefix call) (fun ps q =>
    bindReply (callableResultReply src ctx q call) (fun result stop => .hit (ps, result) stop {}))

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {r : Rule}

theorem callableProbeOperand_eq (probe : ctx.flags.typeProbe = true) :
    callableProbeOperand src ctx pos call =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .typeDelimiter with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if typeOperandBoundary t.kind then .hit (Node.missingType (ctx.enter .signatureReturn) pos) pos {}
        else call .type_or_predicate (ctx.enter .signatureReturn) pos := by
  have inherited : (ctx.enter .signatureReturn).flags.typeProbe = true := probe
  change typeOperandReply src (ctx.enter .signatureReturn) pos
    (call .type_or_predicate (ctx.enter .signatureReturn) pos) = _
  rw [typeOperandReply, ite_eq_left inherited] <;> rfl

theorem callableProbeTarget_arrow {t : Token} (arrow : t.kind = .arrow) :
    cutReply pos (callableProbeTarget src ctx pos t call) =
      prependReply {tokens := [t]} (cutReply pos (callableProbeOperand src ctx t.span.stop call)) := by
  rw [callableProbeTarget, ite_eq_left arrow]
  cases callableProbeOperand src ctx t.span.stop call with
  | fail why => cases why <;> rfl
  | hit => rfl

private theorem signatureChecked {α : Type} (kind : TokenKind) (a : Body r α) :
    Doc.eval src.entry src.bytes call ctx pos (.map Prod.snd (.seq (signatureDelimiter kind) a)) =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok t => if t.kind = kind then Doc.eval src.entry src.bytes call ctx pos a else .fail (.syntaxError t.span.start) := by
  rw [Doc.eval, Doc.eval, signatureDelimiter, Doc.eval, Doc.eval]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = kind
    · simp only [beq_iff_eq, ite_eq_left hk]
      cases Doc.eval src.entry src.bytes call ctx pos a <;> simp [Derivation.append]
    · simp [hk]

theorem eval_callableParameters (afterPrefix : Bool) :
    let args : Body r Delimited := .map Prod.snd (.seq (signatureDelimiter .leftParen)
      (.within (.parameters .ordinary) (.ref .parameter_list)))
    Doc.eval src.entry src.bytes call ctx pos (if afterPrefix then .choice missingParameters args else args) =
      callableParametersReply src ctx pos afterPrefix call := by
  dsimp only
  cases afterPrefix with
  | false =>
    simp [signatureChecked, Doc.eval_within, Doc.eval_ref, callableParametersReply]
  | true =>
    simp only [↓reduceIte, Doc.eval_choice, signatureChecked, Doc.eval_within, Doc.eval_ref,
      callableParametersReply]
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error =>
      cases probe : ctx.flags.typeProbe <;> simp [missingParameters, Doc.eval, hs, probe, choiceReply]
    | ok t =>
      rw [missingParameters_result hs]
      by_cases hk : t.kind = .leftParen <;> cases ctx.flags.typeProbe <;>
        simp [hk, choiceReply]

private theorem eval_callableOperand :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos
      (.choice (missingTypeAt typeOperandEnd) (.ref .type_or_predicate)) =
      typeOperandReply src ctx pos (call .type_or_predicate ctx pos) := by
  cases probe : ctx.flags.typeProbe with
  | false => simp [typeOperandReply, missingTypeAt, Doc.eval, probe]
  | true =>
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .typeDelimiter with
    | error => simp [typeOperandReply, missingTypeAt, typeOperandEnd, Doc.eval, probe, hs]
    | ok t =>
      cases h : typeOperandBoundary t.kind <;>
        simp [typeOperandReply, Node.missingType, missingTypeAt, typeOperandEnd, Doc.eval,
          probe, hs, h, Derivation.append]

private theorem eval_callableTarget :
    Doc.eval src.entry src.bytes call ctx pos (callableTarget (r := r)) =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok t => callableProbeTarget src ctx pos t call := by
  rw [callableTarget, Doc.eval, Doc.eval, Doc.eval_opt, tok, Doc.eval]
  simp only [Doc.eval_within, eval_callableOperand (src := src)]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .arrow
    · have he : t.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), optReply, callableProbeTarget, ite_eq_left hk,
        callableProbeOperand]
      cases typeOperandReply src (ctx.enter .signatureReturn) t.span.stop
        (call .type_or_predicate (ctx.enter .signatureReturn) t.span.stop) <;> rfl
    · simp only [hk, false_and, ↓reduceIte, optReply, callableProbeTarget, callableProbeOperand]
      cases typeOperandReply src (ctx.enter .signatureReturn) pos
        (call .type_or_predicate (ctx.enter .signatureReturn) pos) <;>
        simp [Derivation.append]

theorem eval_callableResult :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos (.choice probeCallableResult
      (.map Prod.snd (.seq (signatureDelimiter .arrow) (.ref .signature_return)))) =
      callableResultReply src ctx pos call := by
  cases probe : ctx.flags.typeProbe with
  | false =>
    rw [callableResult_strict probe, signatureChecked]
    simp [Doc.eval_ref, callableResultReply, probe]
  | true =>
    rw [callableResult_probe probe, eval_callableTarget (src := src), callableResultReply]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error => rfl
    | ok t => simp only [probe, ↓reduceIte]

theorem eval_callableTail (afterPrefix : Bool) :
    Doc.eval src.entry src.bytes call ctx pos (callableTail (r := r) afterPrefix) =
      callableTailReply src ctx pos afterPrefix call := by
  unfold callableTail
  dsimp only
  rw [Doc.eval_seq, eval_callableParameters (src := src)]
  simp only [eval_callableResult (src := src), callableTailReply]

end Spec.TypeScript.Full
