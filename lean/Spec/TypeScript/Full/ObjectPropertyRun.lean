import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ObjectDataRun
import Spec.TypeScript.Full.ValueAccessorRun
import Spec.TypeScript.Full.MethodRun

namespace Spec.TypeScript.Full

open Initial

def propertyFallback (src : Read.Input) (ctx : Context) (pos d : Nat) (extra : Rule → Bool) : Reply Node :=
  let call := Read.run (incremental extra) src d
  let c := ctx.enter .objectMember
  choiceReply (markReply .property "getter" pos (call .get_accessor c pos))
    (choiceReply (markReply .property "setter" pos (call .set_accessor c pos))
      (choiceReply (markReply .property "method" pos (call .method_declaration c pos))
        (dataReply src ctx pos d extra)))

variable {src : Read.Input} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

private theorem choosePair (first second third : Reply Node) :
    choiceReply (choiceReply first second) third =
      choiceReply first (choiceReply second third) := by
  cases first with
  | hit => rfl
  | fail why => cases why <;> rfl

private theorem nextProperty (assignment : Nat → Reply Node) (rest : Reply Node) :
    choiceReply (spreadReply .property src ctx pos assignment (.fail .miss)) rest =
      spreadReply .property src ctx pos assignment rest := by
  unfold spreadReply
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = .ellipsis
    · simp only [ite_eq_left h]
      have keep : ∀ a : Reply Node, a ≠ .fail .miss → choiceReply a rest = a := by
        intro a committed
        cases a with
        | hit => rfl
        | fail why => cases why <;> first | rfl | exact False.elim (committed rfl)
      exact keep _ SpreadTarget.finish_committed
    simp only [ite_eq_right h]
    rfl

theorem run_incremental_property_complete (d : Nat) (on : extra .property = true) :
    Read.run (incremental extra) src (d + 1) .property ctx pos =
      spreadReply .property src ctx pos
        (Read.run (incremental extra) src d .assignment_expression (ctx.enter .freshAssignment))
        (propertyFallback src ctx pos d extra) := by
  rw [Read.incremental_step (body := property) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos
    (.choice (.choice spreadAssignment (.within .objectMember objectMember)) dataPart) = _
  rw [Doc.eval_choice, Doc.eval_choice, eval_spreadAssignment (src := src), Doc.eval_within, eval_dataPart (src := src), objectMember,
    Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref, Doc.eval_choice, Doc.eval_tag,
    ite_eq_left (by rfl), Doc.eval_ref, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref,
    choosePair, nextProperty, choosePair, choosePair]
  rfl

end Spec.TypeScript.Full
