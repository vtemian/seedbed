import Proofs.TypeScript.Lexical.Token
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.tree.Arena

@[step]
theorem arena_empty_spec : empty ⦃ a => a.nodes.val = [] ⦄ := by
  simp [empty]

@[step]
theorem arena_push_spec (a : Arena) (n : Node) (h32 : U32.max < Usize.max) :
    push a n ⦃ r a' =>
      (r = .Err .TooLarge ∧ a' = a ∧ U32.max < a.nodes.val.length) ∨
      ∃ id, r = .Ok id ∧ id.val = a.nodes.val.length ∧ id.val ≤ U32.max ∧
        a'.nodes.val = a.nodes.val ++ [n] ⦄ := by
  unfold push
  step as ⟨r, hok, herr⟩
  cases r with
  | Ok _ =>
    simp only []
    have hle : a.nodes.len.val ≤ U32.max := by
      by_contra h
      cases herr (by scalar_tac)
    step as ⟨v, hv⟩
    exact Or.inr ⟨a.nodes.len, rfl, by scalar_tac, by scalar_tac, hv⟩
  | Err e =>
    simp only [WP.spec_ok]
    refine Or.inl ⟨rfl, rfl, ?_⟩
    by_contra h
    obtain ⟨x, hx, _⟩ := hok (by scalar_tac)
    cases hx

@[step]
theorem arena_node_spec (a : Arena) (id : NodeId) :
    node a id ⦃ r => r = a.nodes.val[id.val]? ⦄ := by
  unfold node
  dsimp only
  split
  · step as ⟨n, hn⟩
    rw [List.getElem?_eq_getElem (by scalar_tac), hn]
  · rw [List.getElem?_eq_none (by scalar_tac)]
    simp

end seedbed_typescript.tree.Arena
