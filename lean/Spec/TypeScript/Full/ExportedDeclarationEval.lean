import Spec.TypeScript.Full.CallEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat} {n : Node} {tr : Derivation}

theorem modifiedDeclaration_export {r} {ambient isDefault isAsync : Bool}
    (hit : eval src call ctx pos (modifiedDeclaration (r := r) (some isDefault) ambient isAsync) =
      .hit n stop tr) :
    ∃ ms q front, eval src call ctx pos (modifierGroups (r := r)) = .hit ms q front ∧
      (ms.values.any (fun m => m.kind == .exportKeyword)) = true ∧
      (ms.values.any (fun m => m.kind == .defaultKeyword)) = isDefault ∧
      (ms.values.any (fun m => m.kind == .declareKeyword)) = ambient ∧
      (ms.values.any (fun m => m.kind == .asyncKeyword)) = isAsync := by
  obtain ⟨⟨ms, _⟩, hp, _⟩ := eval_map_hit.mp hit
  obtain ⟨q, front, _, hg, _, _⟩ := eval_seq_hit.mp hp
  rw [eval] at hg
  split at hg
  · contradiction
  · rename_i items endPos trace parsed
    split at hg
    · rename_i guardPass
      cases hg
      refine ⟨_, _, _, parsed, ?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at guardPass
      have ex := guardPass.1.1
      unfold exportModifier at ex
      split at ex
      · exact ⟨by assumption, Option.some.inj ex, guardPass.1.2, guardPass.2⟩
      · contradiction
    · contradiction

end Spec.TypeScript.Full
