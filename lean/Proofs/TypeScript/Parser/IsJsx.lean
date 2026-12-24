import Proofs.TypeScript.Parser.PostfixForms
import Proofs.TypeScript.Parser.State
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.postfix

open Spec.TypeScript Spec.TypeScript.Initial

theorem is_jsx_spec {src : Source} {s : Parser} {id : tree.NodeId} {v : Node}
    (h : Means src s.arena id v) : is_jsx s id ⦃ r => r = isJsx v ⦄ := by
  obtain ⟨⟨span, kind⟩, hn, hd⟩ := h.lookup
  unfold is_jsx
  step as ⟨o, ho⟩
  rw [ho, hn]
  unfold decodeNode at hd
  split at hd
  · obtain ⟨shape, hk, rfl⟩ := Option.map_eq_some_iff.mp hd
    cases kind <;> simp [decodeKind, Option.bind_eq_some_iff] at hk
    all_goals
      repeat obtain ⟨_, _, hk⟩ := hk
      simp [isJsx, Node.kind]
  · contradiction

end seedbed_typescript.parser.postfix
