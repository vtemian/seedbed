import Spec.TypeScript.Full.MemberStopRun
import Spec.TypeScript.Full.CallableTailRun

namespace Spec.TypeScript.Full

open Initial

abbrev SignatureBuilder := Option Delimited → Delimited → Option Node → Nat → Node

def signatureAhead (k : TokenKind) : Bool := k == .leftParen || k == .less

def memberResultReply (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) :
    Reply (Option Node) :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if !ctx.flags.typeProbe && t.kind == .arrow then .fail (.syntaxError t.span.start)
    else optReply pos (call .signature_return ctx pos)

def signatureFinish (src : Source) (ctx : Context) (pos : Nat) (call : Call Value)
    (build : Nat → Node) : Reply Node :=
  bindReply (memberStopReply src ctx pos call) fun stop q => .hit (build stop) q {}

def signatureResult (src : Source) (ctx : Context) (pos : Nat) (call : Call Value)
    (build : Option Node → Nat → Node) : Reply Node :=
  bindReply (memberResultReply src ctx pos call) fun ty q => signatureFinish src ctx q call (build ty)

def signatureParameters (src : Source) (ctx : Context) (anchor pos : Nat) (call : Call Value)
    (build : Delimited → Option Node → Nat → Node) : Reply Node :=
  bindReply (cutReply anchor (callableParametersReply src ctx pos false call))
    fun ps q => signatureResult src ctx q call (build ps)

def signatureTailReply (src : Source) (ctx : Context) (pos : Nat) (call : Call Value)
    (build : SignatureBuilder) : Reply Node :=
  bindReply (optReply pos (call .type_parameters ctx pos)) fun ts q =>
    signatureParameters src ctx pos q call (build ts)

variable {src : Source} {ctx : Context} {pos start : Nat} {call : Call Value} {r : Rule}

theorem eval_signatureStart :
    eval src call ctx pos (signatureStart (r := r)) =
      match scan src pos .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok t => if signatureAhead t.kind then .hit t pos {} else .fail .miss := by
  rw [signatureStart, eval, eval]
  cases scan src pos .normal ctx.mode <;> rfl

theorem eval_memberParameters :
    eval src call ctx pos (memberParameters (r := r)) =
      callableParametersReply src ctx pos false call :=
  eval_callableParameters (r := r) false

theorem eval_memberResult :
    eval src call ctx pos (memberResult (r := r)) = memberResultReply src ctx pos call := by
  rw [memberResult, eval, eval, eval, eval, memberResultReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases h : (!ctx.flags.typeProbe && t.kind == .arrow) = true
    · simp [h]
    simp only [ite_eq_right h, eval_opt, eval_ref]
    cases optReply pos (call .signature_return ctx pos) <;> simp [Derivation.append]

theorem cut_memberResultReply :
    cutReply start (memberResultReply src ctx pos call) = memberResultReply src ctx pos call := by
  rw [memberResultReply]
  split
  · rfl
  split
  · rfl
  exact import_cut_opt _

theorem eval_signatureTail (build : SignatureBuilder) :
    bindReply (cutReply pos (eval src call ctx pos (signatureTail (r := r))))
      (fun v q => .hit (build v.1 v.2.1 v.2.2.1 v.2.2.2) q {}) =
        signatureTailReply src ctx pos call build := by
  simp only [signatureTail, eval_seq, eval_memberParameters, eval_memberResult, eval_memberStop,
    eval_opt, eval_ref, import_cut_bind, import_cut_opt, cut_memberResultReply, cut_memberStopReply,
    bindReply_assoc, bindReply_pure, signatureTailReply, signatureParameters, signatureResult,
    signatureFinish, show ∀ (α : Type) (a : α) (p q : Nat),
      cutReply p (.hit a q {}) = .hit a q {} from fun _ _ _ _ => rfl]

theorem signatureTailReply_committed (build : SignatureBuilder) :
    signatureTailReply src ctx pos call build ≠ .fail .miss := by
  rw [← eval_signatureTail (r := .call_signature)]
  cases eval src call ctx pos (signatureTail (r := .call_signature)) with
  | fail why => cases why <;> simp [cutReply, bindReply]
  | hit => simp [cutReply, bindReply]

end Spec.TypeScript.Full
