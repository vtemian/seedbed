import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ArrowResult

namespace Spec.TypeScript.Full

open Initial

def parenArrowBranch (isAsync generic definite : Bool) : Body .arrow_function Node :=
  let head := delimitedArrowHead isAsync generic
  let body := arrowBody isAsync
  if definite then
    .mapWithContext (fun ctx (h, n) => ArrowHead.build ctx h n)
      (.cut (.seq head (.within .freshAssignment body)))
  else possibleArrow head body

def parenArrowLabel (isAsync generic : Bool) : String :=
  if generic then (if isAsync then "async_generic" else "generic")
  else if isAsync then "async_parenthesized" else "parenthesized"

def parenArrowSelected (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value)
    (isAsync generic definite : Bool) : Reply Node :=
  markReply .arrow_function (parenArrowLabel isAsync generic) pos
    (Doc.eval src.entry src.bytes call ctx pos (parenArrowBranch isAsync generic definite))

def parenSelect (probe : Reply ArrowDecision) (selected : Bool → Reply Node)
    (rest : Reply Node) : Reply Node :=
  match probe with
  | .fail .miss | .hit .declined _ _ => rest
  | .fail why => .fail why
  | .hit .possible _ _ => selected false
  | .hit .definite _ _ => selected true

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat}

theorem arrowChoice_last (first : Reply Node) : choiceReply first (.fail .miss) = first := by
  cases first with
  | fail why => cases why <;> rfl
  | hit => rfl

theorem eval_parenChoice (label : Alternative .arrow_function) (isAsync generic : Bool)
    (active : enabled .arrow_function label ctx = true)
    (correct : label.val = parenArrowLabel isAsync generic) (rest : Reply Node)
    (exclusive : ∀ {v stop tr}, arrowDecisionReply src ctx pos isAsync generic = .hit v stop tr →
      rest = .fail .miss) :
    choiceReply (Doc.eval src.entry src.bytes call ctx pos (delimitedArrow label isAsync generic)) rest =
      parenSelect (arrowDecisionReply src ctx pos isAsync generic)
        (parenArrowSelected src ctx pos call isAsync generic) rest := by
  have probe := eval_arrowDecision (src := src) (ctx := ctx) (pos := pos) (call := call) isAsync generic
  rw [delimitedArrow, Doc.eval_tag, ite_eq_left active, correct]
  cases hd : arrowDecisionReply src ctx pos isAsync generic with
  | fail why =>
    rw [hd] at probe
    cases why <;> simp only [Form.mapWithContext, Doc.eval, probe, markReply, choiceReply, parenSelect]
  | hit v q tr =>
    rw [hd] at probe
    obtain ⟨hq, ht⟩ := arrowDecision_hit probe
    subst q
    subst tr
    rw [exclusive hd, arrowChoice_last]
    cases v with
    | declined =>
      simp only [Form.mapWithContext, Doc.eval, probe, markReply, parenSelect,
        show (ArrowDecision.declined == .definite) = false by rfl,
        show (ArrowDecision.declined == .possible) = false by rfl, Bool.false_eq_true, ↓reduceIte]
    | possible =>
      rw [Doc.eval_choice, Doc.eval_mapWithContext, Doc.eval, Doc.eval, Doc.eval, Doc.eval, probe]
      simp only [show (ArrowDecision.possible == .definite) = false by rfl,
        Bool.false_eq_true, ↓reduceIte, choiceReply]
      rw [Doc.eval, probe]
      simp only [show (ArrowDecision.possible == .possible) = true by rfl, parenSelect,
        parenArrowSelected, parenArrowBranch, Bool.false_eq_true, ↓reduceIte]
      cases Doc.eval src.entry src.bytes call ctx pos (possibleArrow (delimitedArrowHead isAsync generic)
        (arrowBody isAsync)) <;> rfl
    | definite =>
      rw [Doc.eval_choice, Doc.eval_mapWithContext, Doc.eval, Doc.eval, Doc.eval, Doc.eval, probe]
      simp only [show (ArrowDecision.definite == .definite) = true by rfl, parenSelect,
        parenArrowSelected, parenArrowBranch, ↓reduceIte, Doc.eval_mapWithContext, Doc.eval_cut]
      cases Doc.eval src.entry src.bytes call ctx pos (.seq (delimitedArrowHead isAsync generic)
          (.within .freshAssignment (arrowBody isAsync))) with
      | fail why => cases why <;> rfl
      | hit => rfl

end Spec.TypeScript.Full
