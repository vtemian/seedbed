import Spec.TypeScript.Full.ProbeParameterTokens
import Spec.TypeScript.Full.ArrayItemsRun

namespace Spec.TypeScript.Full

open Initial

def probeParameterAfterInit (src : Source) (ctx : Context) (pos : Nat)
    (child : Reply Node) : Reply ProbeEntry :=
  match optReply pos child with
  | .fail why => .fail why
  | .hit _ q tr => prependReply tr (probeParameterComma src ctx none q)

def probeParameterAfterType (src : Source) (call : Call Value) (ctx : Context)
    (pos : Nat) (child : Reply Node) : Reply ProbeEntry :=
  match optReply pos child with
  | .fail why => .fail why
  | .hit _ q tr =>
    prependReply tr (probeParameterAfterInit src ctx q (call .initializer ctx q))

def probeParameterAnnotation (src : Source) (call : Call Value) (ctx : Context) (pos : Nat) :
    Reply ProbeEntry :=
  probeParameterAfterType src call ctx pos (call .annotation ctx pos)

def probeParameterQuestion (src : Source) (call : Call Value) (ctx : Context) (pos : Nat) :
    Reply ProbeEntry :=
  match probeOptionalToken src ctx pos .question with
  | .fail why => .fail why
  | .hit _ q tr => prependReply tr (probeParameterAnnotation src call ctx q)

def probeParameterAfterGroups (src : Source) (call : Call Value) (ctx : Context)
    (t : Token) (groups : Reply (Items Node)) : Reply ProbeEntry :=
  match probeParameterPrefix t groups with
  | .fail .miss =>
    if probeParameterStalled t.kind then .hit (none, none) t.span.stop {tokens := [t]}
    else .fail .miss
  | .fail why => .fail why
  | .hit _ q tr => prependReply tr (probeParameterQuestion src call ctx q)

def probeParameterMissing (src : Source) (d : Nat) (extra : Rule → Bool) (ctx : Context)
    (pos : Nat) : Reply ProbeEntry :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .question then
      prependReply {tokens := [t]}
        (probeParameterAnnotation src (run (incremental extra) src d) ctx t.span.stop)
    else probeParameterAfterGroups src (run (incremental extra) src d) ctx t
      (modifierGroupsReply src d extra (ctx.enter .parameterModifiers) pos)

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {child : Reply Node}

theorem probePrepend_committed {α : Type} {a : Reply α} {tr : Derivation}
    (h : a ≠ .fail .miss) : prependReply tr a ≠ .fail .miss := by
  cases a with
  | hit => simp [prependReply]
  | fail => exact h

theorem probeChoice_committed {α : Type} {a b : Reply α} (h : a ≠ .fail .miss) :
    choiceReply a b = a := by
  cases a with
  | hit => rfl
  | fail why => cases why <;> first | contradiction | rfl

theorem probeParameterAfterInit_committed :
    probeParameterAfterInit src ctx pos child ≠ .fail .miss := by
  unfold probeParameterAfterInit
  cases child with
  | hit => exact probePrepend_committed probeParameterComma_committed
  | fail why =>
    cases why
    case miss => exact probePrepend_committed probeParameterComma_committed
    all_goals simp [optReply]

theorem probeParameterAnnotation_committed :
    probeParameterAnnotation src call ctx pos ≠ .fail .miss := by
  unfold probeParameterAnnotation probeParameterAfterType
  cases call .annotation ctx pos with
  | hit => exact probePrepend_committed probeParameterAfterInit_committed
  | fail why =>
    cases why
    case miss => exact probePrepend_committed probeParameterAfterInit_committed
    all_goals simp [optReply]

theorem eval_namelessParameter :
    eval src call ctx pos namelessParameter =
      match eval src call ctx pos namelessParameterHead with
      | .fail why => .fail why
      | .hit _ q tr => prependReply tr (probeParameterAnnotation src call ctx q) := by
  rw [namelessParameter, eval, eval]
  cases eval src call ctx pos namelessParameterHead with
  | fail => rfl
  | hit head q tr =>
    dsimp only [probeParameterAnnotation, probeParameterAfterType]
    rw [eval, eval_opt, eval_ref]
    cases optReply q (call .annotation ctx q) with
    | fail => rfl
    | hit ty next body =>
      dsimp only [probeParameterAfterInit]
      rw [eval, eval_opt, eval_ref]
      cases optReply next (call .initializer ctx next) with
      | fail => rfl
      | hit init p last =>
        dsimp only [probeParameterComma]
        rw [eval_probeOptionalToken (kind := .comma) (by decide)]
        cases probeOptionalToken src ctx p .comma <;> rfl

end Spec.TypeScript.Full
