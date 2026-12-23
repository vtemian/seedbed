import Spec.TypeScript.Full.SignatureTailRun
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def namedQuestion (src : Source) (ctx : Context) (pos : Nat) : Reply (Option Node) :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .question then
      .hit (some (Node.inContext ctx t.span .questionToken .nil)) t.span.stop
        ⟨[t], [⟨.named_signature, "optional", pos, t.span.stop⟩]⟩
    else .hit none pos {}

def propertySignatureInit (src : Source) (ctx : Context) (pos : Nat) (call : Call Value)
    (key : Node) (question ty : Option Node) : Reply Node :=
  bindReply (optReply pos (call .initializer ctx pos)) fun init q =>
    signatureFinish src ctx q call (fun p => NamedTail.build ctx key question (.property ty init p))

def propertySignatureReply (src : Source) (ctx : Context) (pos : Nat) (call : Call Value)
    (key : Node) (question : Option Node) : Reply Node :=
  bindReply (optReply pos (call .annotation ctx pos)) fun ty q =>
    propertySignatureInit src ctx q call key question ty

def namedSelect (src : Source) (ctx : Context) (pos : Nat) (call : Call Value)
    (key : Node) (question : Option Node) (k : TokenKind) : Reply Node :=
  if signatureAhead k then markReply .named_signature "method" pos
    (signatureTailReply src ctx pos call
      (fun ts ps ty p => NamedTail.build ctx key question (.method ts ps ty p)))
  else markReply .named_signature "property" pos
    (propertySignatureReply src ctx pos call key question)

def namedAfterQuestion (src : Source) (ctx : Context) (pos : Nat) (call : Call Value)
    (key : Node) (question : Option Node) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t => namedSelect src ctx pos call key question t.kind

def namedAfterKey (src : Source) (ctx : Context) (pos : Nat) (call : Call Value)
    (key : Node) : Reply Node :=
  bindReply (namedQuestion src ctx pos) fun question q =>
    namedAfterQuestion src ctx q call key question

def namedSignatureReply (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) :
    Reply Node :=
  bindReply (markReply .named_signature "name" pos (call .property_name ctx pos)) fun key q =>
    namedAfterKey src ctx q call key

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem eval_namedQuestion :
    eval src call ctx pos (opt signatureQuestion) = namedQuestion src ctx pos := by
  rw [eval_opt, signatureQuestion, eval_tag, ite_eq_left (by rfl)]
  unfold tokenNode
  rw [eval_mapWithContext, tok, eval, namedQuestion.eq_def]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = .question <;> simp [h, optReply, markReply]

private theorem finish_tag (label : String) (key : Node) (question : Option Node)
    (a : Reply NamedTail) :
    bindReply (markReply .named_signature label pos a)
      (fun part q => .hit (NamedTail.build ctx key question part) q {}) =
    markReply .named_signature label pos (bindReply a
      (fun part q => .hit (NamedTail.build ctx key question part) q {})) := by
  cases a <;> rfl

private theorem property_eq (key : Node) (question : Option Node) :
    bindReply (eval src call ctx pos propertyTail)
      (fun part q => .hit (NamedTail.build ctx key question part) q {}) =
    markReply .named_signature "property" pos
      (propertySignatureReply src ctx pos call key question) := by
  rw [propertyTail, eval_tag, ite_eq_left (by rfl), finish_tag]
  simp only [eval_map, eval_seq, eval_opt, eval_ref, eval_memberStop, bindReply_assoc,
    bindReply_pure, propertySignatureReply, propertySignatureInit, signatureFinish] <;> rfl

private theorem select_eq (key : Node) (question : Option Node) :
    bindReply (eval src call ctx pos (.choice methodTail propertyTail))
      (fun part q => .hit (NamedTail.build ctx key question part) q {}) =
    namedAfterQuestion src ctx pos call key question := by
  rw [eval_choice, methodTail, eval_tag, ite_eq_left (by rfl), eval_map, eval_seq,
    eval_signatureStart, namedAfterQuestion]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    cases h : signatureAhead t.kind with
    | false =>
      simpa only [namedSelect, h, Bool.false_eq_true, ↓reduceIte] using!
        property_eq (src := src) (ctx := ctx) (call := call) (pos := pos) key question
    | true =>
      simp only [↓reduceIte, bindReply_pure, eval_cut, bindReply_assoc, namedSelect, h]
      let build : SignatureBuilder := fun ts ps ty p =>
        NamedTail.build ctx key question (.method ts ps ty p)
      have committed : cutReply pos (eval src call ctx pos (signatureTail (r := .named_signature))) ≠
          .fail .miss := by
        cases eval src call ctx pos (signatureTail (r := .named_signature)) with
        | fail why => cases why <;> simp [cutReply]
        | hit => simp [cutReply]
      rw [← eval_signatureTail (r := .named_signature) build]
      cases he : cutReply pos (eval src call ctx pos (signatureTail (r := .named_signature))) with
      | fail why => cases why <;> first | rfl | exact False.elim (committed he)
      | hit => simp [bindReply, choiceReply, markReply, Derivation.append, build]

theorem eval_namedSignature :
    eval src call ctx pos namedSignature = namedSignatureReply src ctx pos call := by
  simp only [namedSignature, eval_importMap, eval_seq, signatureName, eval_tag,
    ite_eq_left (show enabled .named_signature ⟨"name", by decide⟩ ctx = true by rfl),
    eval_ref, eval_namedQuestion, bindReply_assoc, bindReply_pure, namedSignatureReply,
    namedAfterKey, select_eq] <;> rfl

theorem run_incremental_named_signature (d : Nat) (on : extra .named_signature = true) :
    run (incremental extra) src (d + 1) .named_signature ctx pos =
      namedSignatureReply src ctx pos (run (incremental extra) src d) := by
  rw [run, incremental_step (body := namedSignature) on rfl]
  exact eval_namedSignature (call := run (incremental extra) src d)

end Spec.TypeScript.Full
