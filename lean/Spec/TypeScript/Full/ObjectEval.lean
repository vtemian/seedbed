import Spec.TypeScript.CommaOrder
import Spec.TypeScript.EvalPeek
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
  obtain ⟨⟨_, value⟩, pair, rfl⟩ := eval_map_hit.mp step
  obtain ⟨_, _, rest, head, body, _⟩ := eval_seq_hit.mp pair
  obtain ⟨_, rfl, _⟩ := peek_hit_iff.mp (eval_validate_hit.mp head).1
  exact child _ value q rest body

end Spec.TypeScript.Full
