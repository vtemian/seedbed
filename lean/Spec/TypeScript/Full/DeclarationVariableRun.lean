import Spec.TypeScript.Full.VariableAhead
import Spec.TypeScript.Full.DeclarationEval

namespace Spec.TypeScript.Full

open Initial

def declarationCheck (start : Nat) (test : Bool) : Reply Unit :=
  if test then .hit () start {} else .fail .miss

variable {src : Source} {call : Call Value} {ctx : Context} {pos start : Nat}
  {r : Rule} {word : Token}

private theorem keepLast (x : Reply Token) : choiceReply x (.fail .miss) = x := by
  cases x with
  | hit => rfl
  | fail why => cases why <;> rfl

private theorem nextChoice (x : Reply Token) : choiceReply (.fail .miss) x = x := rfl

private theorem variableStartPart (hs : scan src pos .normal ctx.mode = .ok word)
    (kind : DeclarationKind) (h : word.kind = kind.keyword) :
    eval (owner := r) src call ctx pos variableLead = eval (owner := r) src call ctx pos kind.lead := by
  rw [variableLead]
  simp only [eval_choice]
  cases kind <;> simp only [DeclarationKind.keyword] at h <;>
    simp [DeclarationKind.lead, letLead, constLead, resourceLead, awaitUsingLead,
      eval, tok, hs, h, keepLast, nextChoice]

theorem variableLeadMiss (hs : scan src pos .normal ctx.mode = .ok word)
    (hv : variableKeyword word.kind = none) :
    eval (owner := r) src call ctx pos variableLead = .fail .miss := by
  have ne : ∀ kind : DeclarationKind, word.kind ≠ kind.keyword := by
    rintro kind eq
    rw [eq] at hv
    cases kind <;> simp [DeclarationKind.keyword, variableKeyword] at hv
  have n0 : word.kind ≠ .kwVar := ne .var
  have n1 : word.kind ≠ .kwLet := ne .letBinding
  have n2 : word.kind ≠ .kwConst := ne .const
  have n3 : word.kind ≠ .kwUsing := ne .usingResource
  have n4 : word.kind ≠ .kwAwait := ne .awaitUsing
  simp [variableLead, letLead, constLead, awaitUsingLead, resourceLead, eval, tok, hs,
    n0, n1, n2, n3, n4]

theorem variableLeadLook (hs : scan src pos .normal ctx.mode = .ok word) :
    lookReply start (eval (owner := r) src call ctx pos variableLead) =
      declarationCheck start (variableAhead src ctx pos).isSome := by
  cases hv : variableKeyword word.kind with
  | none => rw [variableLeadMiss hs hv, variableAhead, hs]; simp [hv, declarationCheck, lookReply, Failure.speculate]
  | some kind =>
    have h : word.kind = kind.keyword := by
      unfold variableKeyword at hv
      split at hv
      next eq => cases hv; exact eq
      split at hv
      next eq => cases hv; exact eq
      split at hv
      next eq => cases hv; exact eq
      split at hv
      next eq => cases hv; exact eq
      split at hv
      next eq => cases hv; exact eq
      contradiction
    rw [variableStartPart hs kind h]
    have look := eval_variableLook (src := src) (call := call) (ctx := ctx)
      (pos := pos) (r := r) kind
    rw [eval_look] at look
    have changeStart (a : Reply Token) (b : Bool)
        (eq : lookReply pos a = declarationCheck pos b) :
        lookReply start a = declarationCheck start b := by
      cases a <;> cases b <;> simp [lookReply, declarationCheck] at eq ⊢ <;> exact eq
    apply changeStart
    rw [look, variableAhead, hs]
    simp only [hv]
    cases variableAllowed src ctx word.span.stop kind <;> simp [declarationCheck]

end Spec.TypeScript.Full
