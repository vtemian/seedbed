import Spec.TypeScript.Full.ModifierGroupRun
import Spec.TypeScript.Full.ModifierGroupEval
import Spec.TypeScript.Full.ParameterEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {d pos stop : Nat} {ctx : Context} {extra : Rule → Bool}

theorem modifierGroupsReply_head {v : Items Node} {tr : Derivation}
    (hit : modifierGroupsReply src d extra ctx pos = .hit v stop tr) :
    ∃ p, v.values.head?.map (·.span.start) = some p ∧ p ≤ stop := by
  rw [← eval_modifierGroups (r := .parameter)] at hit
  have fill := eval_pendingStable src ((incremental_unrestrict extra).run_stable src d)
    ctx pos (modifierGroups (r := .parameter))
  rw [fill.fixed (by simp [hit])] at hit
  have stable := eval_stable src (run_stable grammar src d 3) ctx pos (modifierGroups (r := .parameter))
  rw [stable.resolve_left (by simp [hit])] at hit
  obtain ⟨_, _, ne, order⟩ := modifierGroups_hit hit
  obtain ⟨p, head, _, lt⟩ := order.spans.first_bounds ne
  exact ⟨p, head, Nat.le_of_lt lt⟩

theorem incremental_this_parameter_shape {v : Node} {tr : Derivation}
    (hit : run (incremental extra) src d .this_parameter ctx pos = .hit v stop tr) :
    ∃ kw ty, v = Node.thisParameter ctx kw ty stop := by
  have fill := (incremental_unrestrict extra).run_stable src d .this_parameter ctx pos
  rw [fill.fixed (by simp [hit])] at hit
  cases d with
  | zero => cases hit
  | succ d =>
    change eval src (run grammar src d) ctx pos thisParameter = _ at hit
    obtain ⟨_, _, hm, _⟩ := eval_tag_hit.mp hit
    obtain ⟨⟨kw, ty, _⟩, pair, eq⟩ := eval_mapWithContext_hit.mp hm
    obtain ⟨_, _, _, _, tail, _⟩ := eval_seq_hit.mp pair
    obtain ⟨_, _, _, _, last, _⟩ := eval_seq_hit.mp tail
    rw [eval_here] at last
    cases last
    exact ⟨kw, ty, eq⟩

end Spec.TypeScript.Full
