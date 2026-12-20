import Spec.TypeScript.Projection

namespace Spec.TypeScript.Initial

def Field.nodes {α} : Field α → List α
  | .child v => v.toList
  | .children vs => vs.toList.flatMap Items.values
  | _ => []

def Shape.children {α} (k : Shape α) : List α :=
  k.project.2.flatMap (fun x => x.2.nodes)

private theorem item_lt {x : Node} {xs : Items Node} (h : x ∈ xs.values) :
    sizeOf x < sizeOf xs := by
  cases xs
  apply Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem h)
  simp
  grind

theorem Node.child_lt {root child : Node} (h : child ∈ root.kind.children) :
    sizeOf child < sizeOf root := by
  obtain ⟨_, k⟩ := root
  cases k
  all_goals repeat first | cases ‹Option (Items Node)› | cases ‹Option Node›
  all_goals simp [kind, Shape.children, Shape.project, Field.nodes] at h ⊢
  all_goals grind only [→ item_lt]

def Node.preorder (root : Node) : List Node :=
  root :: root.kind.children.attach.flatMap (fun x => x.val.preorder)
termination_by sizeOf root
decreasing_by exact Node.child_lt x.property

theorem Node.preorder_eq (root : Node) :
    root.preorder = root :: root.kind.children.flatMap Node.preorder := by
  rw [preorder, ← List.flatMap_map Subtype.val Node.preorder]
  simp

end Spec.TypeScript.Initial
