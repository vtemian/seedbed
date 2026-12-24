import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.DelimitedArrowHeadRun

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem eval_disabledArrow (d : Nat) (label : Alternative .arrow_function)
    (isAsync generic : Bool) (active : enabled .arrow_function label ctx = true)
    (disabled : extra (delimitedTarget generic) = false) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos (delimitedArrow label isAsync generic) =
      .fail (delimitedIssue src ctx pos d isAsync generic) := by
  have probe := eval_arrowDecision (src := src) (ctx := ctx) (pos := pos)
    (call := Read.run (incremental extra) src d) isAsync generic
  rw [delimitedArrow, Doc.eval_tag, ite_eq_left active, delimitedIssue]
  cases hd : arrowDecisionReply src ctx pos isAsync generic with
  | fail why =>
    rw [hd] at probe
    cases why <;> simp only [Form.mapWithContext, Doc.eval, probe, markReply]
  | hit v q tr =>
    rw [hd] at probe
    obtain ⟨hq, ht⟩ := arrowDecision_hit probe
    subst q
    subst tr
    have head := eval_disabledArrowHead (src := src) (d := d) disabled hd
    cases v with
    | declined =>
      simp only [Form.mapWithContext, Doc.eval, probe, markReply,
        show (ArrowDecision.declined == .definite) = false by rfl,
        show (ArrowDecision.declined == .possible) = false by rfl, Bool.false_eq_true, ↓reduceIte]
    | possible =>
      simp only [possibleArrow, Form.mapWithContext, Doc.eval, probe, head, markReply,
        show (ArrowDecision.possible == .definite) = false by rfl,
        show (ArrowDecision.possible == .possible) = true by rfl, Bool.false_eq_true, ↓reduceIte]
    | definite =>
      have keep : delimitedHeadIssue src ctx pos d isAsync generic ≠ .miss :=
        delimitedHeadIssue_committed
      generalize delimitedHeadIssue src ctx pos d isAsync generic = why at keep head ⊢
      cases why
      case miss => exact False.elim (keep rfl)
      all_goals
        simp only [Form.mapWithContext, Doc.eval, probe, head, markReply,
          show (ArrowDecision.definite == .definite) = true by rfl, ↓reduceIte]

theorem eval_delimitedArrow (d : Nat) (label : Alternative .arrow_function)
    (isAsync generic : Bool) (active : enabled .arrow_function label ctx = true)
    (parens : extra .parenthesized_head = false) (types : extra .generic_arrow_head = false) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos (delimitedArrow label isAsync generic) =
      .fail (delimitedIssue src ctx pos d isAsync generic) := by
  apply eval_disabledArrow (src := src) d label isAsync generic active
  cases generic
  · exact parens
  · exact types

def issueChoice (first rest : Failure) : Failure :=
  if first = .miss then rest else first

def delimitedResult (src : Read.Input) (ctx : Context) (pos d : Nat) : Failure :=
  issueChoice (delimitedIssue src ctx pos d false false)
    (issueChoice (delimitedIssue src ctx pos d false true)
      (issueChoice (delimitedIssue src ctx pos d true false)
        (delimitedIssue src ctx pos d true true)))

private theorem failure_choice (first rest : Failure) :
    choiceReply (.fail first) (.fail rest) = (.fail (issueChoice first rest) : Reply Node) := by
  cases first <;> rfl

theorem delimited_choice (src : Read.Input) (ctx : Context) (pos d : Nat) :
    choiceReply (.fail (delimitedIssue src ctx pos d false false))
      (choiceReply (.fail (delimitedIssue src ctx pos d false true))
        (choiceReply (.fail (delimitedIssue src ctx pos d true false))
          (.fail (delimitedIssue src ctx pos d true true)))) =
      (.fail (delimitedResult src ctx pos d) : Reply Node) := by
  simp only [failure_choice, delimitedResult]

end Spec.TypeScript.Full
