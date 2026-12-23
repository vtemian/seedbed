import Spec.TypeScript.Full.AnnotationRun
import Spec.TypeScript.Full.ConstructorTypeEval
import Spec.TypeScript.EvalScope

namespace Spec.TypeScript.Full

open Initial

def callableParametersReply (src : Source) (ctx : Context) (pos : Nat)
    (afterPrefix : Bool) (call : Call Value) : Reply Delimited :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .leftParen then call .parameter_list (ctx.enter (.parameters .ordinary)) pos
    else if afterPrefix && ctx.flags.typeProbe then
      .hit ⟨⟨pos, pos⟩, ⟨⟨pos, pos⟩, [], false⟩⟩ pos {}
    else .fail (.syntaxError t.span.start)

def callableProbeOperand (src : Source) (ctx : Context) (pos : Nat)
    (call : Call Value) : Reply Node :=
  let target := ctx.enter .signatureReturn
  typeOperandReply src target pos (call .type_or_predicate target pos)

def callableProbeTarget (src : Source) (ctx : Context) (pos : Nat) (t : Token)
    (call : Call Value) : Reply Node :=
  if t.kind = .arrow then
    prependReply {tokens := [t]} (callableProbeOperand src ctx t.span.stop call)
  else callableProbeOperand src ctx pos call

def callableResultReply (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if ctx.flags.typeProbe then cutReply pos (callableProbeTarget src ctx pos t call)
    else if t.kind = .arrow then call .signature_return ctx pos
    else .fail (.syntaxError t.span.start)

def callableTailReply (src : Source) (ctx : Context) (pos : Nat)
    (afterPrefix : Bool) (call : Call Value) : Reply (Delimited × Node) :=
  bindReply (callableParametersReply src ctx pos afterPrefix call) (fun ps q =>
    bindReply (callableResultReply src ctx q call) (fun result stop => .hit (ps, result) stop {}))

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {r : Rule}

theorem callableProbeOperand_eq (probe : ctx.flags.typeProbe = true) :
    callableProbeOperand src ctx pos call =
      match scan src pos .typeDelimiter ctx.mode with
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
    eval src call ctx pos (.map Prod.snd (.seq (signatureDelimiter kind) a)) =
      match scan src pos .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok t => if t.kind = kind then eval src call ctx pos a else .fail (.syntaxError t.span.start) := by
  rw [eval, eval, signatureDelimiter, eval, eval]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = kind
    · simp only [beq_iff_eq, ite_eq_left hk]
      cases eval src call ctx pos a <;> simp [Derivation.append]
    · simp [hk]

theorem eval_callableParameters (afterPrefix : Bool) :
    let args : Body r Delimited := .map Prod.snd (.seq (signatureDelimiter .leftParen)
      (.within (.parameters .ordinary) (.ref .parameter_list)))
    eval src call ctx pos (if afterPrefix then .choice missingParameters args else args) =
      callableParametersReply src ctx pos afterPrefix call := by
  dsimp only
  cases afterPrefix with
  | false =>
    simp [signatureChecked, eval_within, eval_ref, callableParametersReply]
  | true =>
    simp only [↓reduceIte, eval_choice, signatureChecked, eval_within, eval_ref,
      callableParametersReply]
    cases hs : scan src pos .normal ctx.mode with
    | error =>
      cases probe : ctx.flags.typeProbe <;> simp [missingParameters, eval, hs, probe, choiceReply]
    | ok t =>
      rw [missingParameters_result hs]
      by_cases hk : t.kind = .leftParen <;> cases probe : ctx.flags.typeProbe <;>
        simp [hk, probe, choiceReply]

private theorem eval_callableOperand :
    eval (owner := r) src call ctx pos
      (.choice (missingTypeAt typeOperandEnd) (.ref .type_or_predicate)) =
      typeOperandReply src ctx pos (call .type_or_predicate ctx pos) := by
  cases probe : ctx.flags.typeProbe with
  | false => simp [typeOperandReply, missingTypeAt, eval, probe]
  | true =>
    cases hs : scan src pos .typeDelimiter ctx.mode with
    | error => simp [typeOperandReply, missingTypeAt, typeOperandEnd, eval, probe, hs]
    | ok t =>
      cases h : typeOperandBoundary t.kind <;>
        simp [typeOperandReply, Node.missingType, missingTypeAt, typeOperandEnd, eval,
          probe, hs, h, Derivation.append]

private theorem eval_callableTarget :
    eval src call ctx pos (callableTarget (r := r)) =
      match scan src pos .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok t => callableProbeTarget src ctx pos t call := by
  rw [callableTarget, eval, eval, eval_opt, tok, eval]
  simp only [eval_within, eval_callableOperand]
  cases scan src pos .normal ctx.mode with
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
    eval (owner := r) src call ctx pos (.choice probeCallableResult
      (.map Prod.snd (.seq (signatureDelimiter .arrow) (.ref .signature_return)))) =
      callableResultReply src ctx pos call := by
  cases probe : ctx.flags.typeProbe with
  | false =>
    rw [callableResult_strict probe, signatureChecked]
    simp [eval_ref, callableResultReply, probe]
  | true =>
    rw [callableResult_probe probe, eval_callableTarget, callableResultReply]
    cases scan src pos .normal ctx.mode with
    | error => rfl
    | ok t => simp only [probe, ↓reduceIte]

theorem eval_callableTail (afterPrefix : Bool) :
    eval src call ctx pos (callableTail (r := r) afterPrefix) =
      callableTailReply src ctx pos afterPrefix call := by
  unfold callableTail
  dsimp only
  rw [eval_seq, eval_callableParameters]
  simp only [eval_callableResult, callableTailReply]

end Spec.TypeScript.Full
