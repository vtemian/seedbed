import Spec.TypeScript.Full.CompleteNames
import Spec.TypeScript.Full.Rules.Call

namespace Spec.TypeScript.Full

theorem Node.callTarget_complete (n : Node) :
    ((n.callTarget none).1.completeNames &&
      ((n.callTarget none).2.toList.flatMap Initial.Items.values).all Node.completeNames) =
      n.completeNames := by
  generalize eq : n.callTarget none = target
  unfold Node.callTarget at eq
  split at eq
  · cases eq
    rw [Node.completeNames_mk]
    simp [Fields.children]
  · cases eq; simp

end Spec.TypeScript.Full
