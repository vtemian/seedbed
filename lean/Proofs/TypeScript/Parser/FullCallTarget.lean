import Spec.TypeScript.Full.CompleteNames
import Spec.TypeScript.Full.Rules.Call

namespace Spec.TypeScript.Full

theorem Node.callTarget_complete (n : Node) :
    ((n.callTarget none).1.completeNames &&
      ((n.callTarget none).2.toList.flatMap Initial.Items.values).all Node.completeNames) =
      n.completeNames := by
  have plain (x : Node) (h : x.callTarget none = (x, none)) :
      ((x.callTarget none).1.completeNames &&
        ((x.callTarget none).2.toList.flatMap Initial.Items.values).all Node.completeNames) =
        x.completeNames := by rw [h]; simp
  cases n with
  | mk span kind fields flags =>
    cases kind <;> try exact plain _ rfl
    cases fields <;> try exact plain _ rfl
    case child a tail =>
      cases tail <;> try exact plain _ rfl
      case optionalMany types rest =>
        cases rest <;> try exact plain _ rfl
        erw [Node.completeNames_mk]
        simp [Fields.children, show (Kind.expressionWithTypeArguments != Kind.identifier) = true by rfl]
        rfl

end Spec.TypeScript.Full
