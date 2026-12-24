import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.StatementConditionRun
import Spec.TypeScript.Full.StatementListRun
import Spec.TypeScript.Full.ControlEval

namespace Spec.TypeScript.Full

open Initial

def controlStep (a : Reply Node) (miss : Reply Node) (next : Node → Nat → Reply Node) : Reply Node :=
  match a with
  | .fail .miss => miss
  | .fail why => .fail why
  | .hit value q tr => prependReply tr (next value q)

def controlCheck (src : Read.Input) (ctx : Context) (p : Nat) (allow : TokenKind → Bool) : Reply Unit :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p .normal with
  | .error e => .fail (.lexical e)
  | .ok t => if allow t.kind then .hit () p {} else .fail (.syntaxError t.span.start)

def controlBrace (src : Read.Input) (ctx : Context) (p : Nat) : Reply Unit :=
  controlCheck src ctx p (· == .leftBrace)

def controlBlock (src : Read.Input) (ctx : Context) (call : Call Value) (p : Nat) : Reply Node :=
  bindReply (controlBrace src ctx p) fun _ q => cutReply q (call .block ctx q)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos start : Nat} {r : Rule}

theorem control_bind (a : Reply Node) (next : Node → Nat → Reply Node) :
    bindReply a next = controlStep a (.fail .miss) next := by
  cases a with
  | fail why => cases why <;> rfl
  | hit => exact import_bind_hit ..

theorem control_opt (p : Nat) (a : Reply Node) (next : Option Node → Nat → Reply Node) :
    bindReply (optReply p a) next =
      controlStep a (next none p) (fun v q => next (some v) q) := by
  cases a with
  | fail why =>
    cases why <;> try rfl
    simp only [optReply, import_bind_hit]
    cases next none p <;> simp [controlStep, prependReply, Derivation.append]
  | hit => exact import_bind_hit ..

theorem control_cut (p : Nat) (a : Reply Node) (next : Node → Nat → Reply Node) :
    bindReply (cutReply p a) next = controlStep a (.fail (.syntaxError p)) next := by
  cases a with
  | fail why => cases why <;> rfl
  | hit => exact import_bind_hit ..

theorem control_recover (a : Reply Node) (next : Node → Nat → Reply Node) :
    bindReply (recoverExpression src ctx pos a) next =
      controlStep a (missingExpressionReply src ctx pos) next := by
  cases a with
  | fail why =>
    cases why <;> try rfl
    rw [recoverExpression_miss, missingExpressionReply]
    split <;> rfl
  | hit => exact import_bind_hit ..

theorem control_pure (a : Reply Node) : bindReply a (fun v q => .hit v q {}) = a := by
  cases a <;> simp [bindReply, Derivation.append]

theorem control_checked {α : Type} (allow : TokenKind → Bool) (next : Nat → Reply α) :
    bindReply (Doc.eval (owner := r) src.entry src.bytes call ctx pos
      (.validate (fun _ t => if allow t.kind then none else some t.span.start) (.peek .normal)))
      (fun _ p => next p) =
      bindReply (controlCheck src ctx pos allow) (fun _ p => next p) := by
  rw [Doc.eval, Doc.eval, controlCheck]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t => cases h : allow t.kind <;> simp [h, bindReply]

theorem eval_controlGate {α : Type} (allow : TokenKind → Bool) (a : Body r α) :
    Doc.eval src.entry src.bytes call ctx pos (.map Prod.snd (.seq
      (.validate (fun _ t => if allow t.kind then none else some t.span.start) (.peek .normal)) a)) =
      bindReply (controlCheck src ctx pos allow) (fun _ q => Doc.eval src.entry src.bytes call ctx q a) := by
  rw [Doc.eval, Doc.eval, Doc.eval, Doc.eval, controlCheck]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    cases h : allow t.kind
    · simp [h, bindReply]
    · cases h' : Doc.eval src.entry src.bytes call ctx pos a <;> simp [h, h', bindReply, Derivation.append]

theorem eval_statementBlock :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos statementBlock = controlBlock src ctx call pos := by
  rw [statementBlock, signatureDelimiter, eval_controlGate (src := src) (· == .leftBrace)]
  simp only [Doc.eval_cut, Doc.eval_ref, controlBlock, controlBrace]

theorem controlBlock_noMiss : controlBlock src ctx call pos ≠ .fail .miss := by
  unfold controlBlock controlBrace controlCheck
  split
  · intro h; cases h
  split
  · rw [bindReply_pure]
    cases call .block ctx pos with
    | fail why => cases why <;> simp [cutReply]
    | hit => simp [cutReply]
  · intro h; cases h

end Spec.TypeScript.Full
