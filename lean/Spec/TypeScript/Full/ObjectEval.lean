import Spec.TypeScript.CommaOrder
import Spec.TypeScript.Full.ExpressionEval

namespace Spec.TypeScript.Full

open Initial

theorem propertyList_order {src : Source} {ctx : Context} {pos stop d : Nat}
    {items : Items Node} {tr : Derivation}
    (hit : run grammar src (d + 1) .property_list ctx pos = .hit items stop tr)
    (child : ∀ p (n : Node) q t, run grammar src d .property ctx p = .hit n q t →
      p ≤ n.span.start ∧ n.span.start ≤ n.span.stop ∧ n.span.stop ≤ q) :
    items.span = ⟨pos, stop⟩ ∧
    (∀ n ∈ items.values, pos ≤ n.span.start ∧ n.span.start ≤ n.span.stop ∧ n.span.stop ≤ stop) ∧
    items.values.Pairwise (fun a b => a.span.stop < b.span.start) := by
  change eval src (run grammar src d) ctx pos propertyList = _ at hit
  obtain ⟨_, _, h, _⟩ := eval_tag_hit.mp hit
  refine ⟨(commaItems_span h).1, commaItems_order Node.span h ?_⟩
  intro p n q t step
  rw [eval_ref] at step
  exact child p n q t step

end Spec.TypeScript.Full
