import Spec.TypeScript.Full.ReadDepth
import Spec.TypeScript.Full.ReadGrowth
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ModifierGroupRun
import Spec.TypeScript.Full.ModifierGroupEval
import Spec.TypeScript.Full.ParameterEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {d pos stop : Nat} {ctx : Context} {extra : Rule → Bool}

theorem modifierGroupsReply_full (r : Rule) {v : Items Node} {tr : Derivation}
    (hit : modifierGroupsReply src d extra ctx pos = .hit v stop tr) :
    Doc.eval src.entry src.bytes (Read.run grammar src (d + 3)) ctx pos
      (modifierGroups (r := r)) = .hit v stop tr := by
  rw [← eval_modifierGroups (src := src) (r := r)] at hit
  have fill := Read.eval_pendingStable src (Read.run_stable (incremental_unrestrict extra) src d)
    ctx pos (modifierGroups (r := r))
  rw [fill.fixed (by simp [hit])] at hit
  have stable := Read.eval_stable src (Read.depth_stable grammar src d 3) ctx pos
    (modifierGroups (r := r))
  rw [stable.resolve_left (by simp [hit])] at hit
  exact hit

theorem modifierGroupsReply_head {v : Items Node} {tr : Derivation}
    (hit : modifierGroupsReply src d extra ctx pos = .hit v stop tr) :
    ∃ p, v.values.head?.map (·.span.start) = some p ∧ p ≤ stop := by
  have hit := modifierGroupsReply_full .parameter hit
  obtain ⟨_, _, ne, order⟩ := modifierGroups_hit hit
  obtain ⟨p, head, _, lt⟩ := order.spans.first_bounds ne
  exact ⟨p, head, Nat.le_of_lt lt⟩

theorem incremental_this_parameter_shape {v : Node} {tr : Derivation}
    (hit : Read.run (incremental extra) src d .this_parameter ctx pos = .hit v stop tr) :
    ∃ kw ty, v = Node.thisParameter ctx kw ty stop := by
  have fill := Read.run_stable (incremental_unrestrict extra) src d .this_parameter ctx pos
  rw [fill.fixed (by simp [hit])] at hit
  cases d with
  | zero => cases hit
  | succ d =>
    change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos thisParameter = _ at hit
    obtain ⟨_, _, hm, _⟩ := Doc.eval_tag_hit.mp hit
    obtain ⟨⟨kw, ty, _⟩, pair, eq⟩ := Doc.eval_mapWithContext_hit.mp hm
    obtain ⟨_, _, _, _, tail, _⟩ := Doc.eval_seq_hit.mp pair
    obtain ⟨_, _, _, _, last, _⟩ := Doc.eval_seq_hit.mp tail
    rw [Doc.eval_here] at last
    cases last
    exact ⟨kw, ty, eq⟩

end Spec.TypeScript.Full
