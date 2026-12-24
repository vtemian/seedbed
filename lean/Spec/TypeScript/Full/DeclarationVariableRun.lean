import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.VariableAhead
import Spec.TypeScript.Full.DeclarationEval

namespace Spec.TypeScript.Full

open Initial

def declarationCheck (start : Nat) (test : Bool) : Reply Unit :=
  if test then .hit () start {} else .fail .miss

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos start : Nat}
  {r : Rule} {word : Token}

private theorem keepLast (x : Reply Token) : choiceReply x (.fail .miss) = x := by
  cases x with
  | hit => rfl
  | fail why => cases why <;> rfl

private theorem nextChoice (x : Reply Token) : choiceReply (.fail .miss) x = x := rfl

private theorem variableStartPart (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok word)
    (kind : DeclarationKind) (h : word.kind = kind.keyword) :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos variableLead = Doc.eval (owner := r) src.entry src.bytes call ctx pos kind.lead := by
  rw [variableLead]
  simp only [Doc.eval_choice]
  cases kind <;> simp only [DeclarationKind.keyword] at h <;>
    simp [DeclarationKind.lead, letLead, constLead, resourceLead, awaitUsingLead,
      Doc.eval, tok, hs, h, keepLast, nextChoice]

theorem variableLeadMiss (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok word)
    (hv : variableKeyword word.kind = none) :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos variableLead = .fail .miss := by
  have ne : ∀ kind : DeclarationKind, word.kind ≠ kind.keyword := by
    rintro kind eq
    rw [eq] at hv
    cases kind <;> simp [DeclarationKind.keyword, variableKeyword] at hv
  have n0 : word.kind ≠ .kwVar := ne .var
  have n1 : word.kind ≠ .kwLet := ne .letBinding
  have n2 : word.kind ≠ .kwConst := ne .const
  have n3 : word.kind ≠ .kwUsing := ne .usingResource
  have n4 : word.kind ≠ .kwAwait := ne .awaitUsing
  simp [variableLead, letLead, constLead, awaitUsingLead, resourceLead, Doc.eval, tok, hs,
    n0, n1, n2, n3, n4]

theorem variableLeadLook (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok word) :
    lookReply start (Doc.eval (owner := r) src.entry src.bytes call ctx pos variableLead) =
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
    rw [Doc.eval_look] at look
    have changeStart (a : Reply Token) (b : Bool)
        (eq : lookReply pos a = declarationCheck pos b) :
        lookReply start a = declarationCheck start b := by
      cases a <;> cases b <;> simp [lookReply, declarationCheck] at eq ⊢; exact eq
    apply changeStart
    rw [look, variableAhead, hs]
    simp only [hv]
    cases variableAllowed src ctx word.span.stop kind <;> simp [declarationCheck]

end Spec.TypeScript.Full
