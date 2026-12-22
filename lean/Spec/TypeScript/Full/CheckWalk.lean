import Spec.TypeScript.Full.ChildRoles

namespace Spec.TypeScript.Full

structure Ancestor where
  parent : Node
  role : String

structure Visit where
  node : Node
  path : List Ancestor

def Node.visits (path : List Ancestor) (n : Node) : List Visit :=
  ⟨n, path⟩ :: n.childRoles.attach.flatMap fun e =>
    e.val.2.visits (⟨n, e.val.1⟩ :: path)
termination_by sizeOf n
decreasing_by exact Node.role_lt e.property

theorem Node.visits_eq (path : List Ancestor) (n : Node) :
    n.visits path = ⟨n, path⟩ :: n.childRoles.flatMap fun e =>
      e.2.visits (⟨n, e.1⟩ :: path) := by
  rw [visits, ← List.flatMap_map Subtype.val
    (fun e : String × Node => e.2.visits (⟨n, e.1⟩ :: path)), List.attach_map_subtype_val]

theorem Node.visits_map (path : List Ancestor) (n : Node) :
    (n.visits path).map Visit.node = n.preorder := by
  have h : (n.childRoles.attach.map Subtype.val).map Prod.snd = n.children := by
    rw [List.attach_map_subtype_val, childRoles_map]
  rw [visits, List.map_cons, List.map_flatMap, preorder_eq, ← h, List.flatMap_map, List.flatMap_map]
  apply congrArg (List.cons n)
  apply congrArg (fun f : {e // e ∈ n.childRoles} → List Node => n.childRoles.attach.flatMap f)
  funext e
  exact visits_map (⟨n, e.val.1⟩ :: path) e.val.2
termination_by sizeOf n
decreasing_by exact Node.role_lt e.property

theorem Node.visits_independent (n : Node) (p q : List Ancestor) :
    (n.visits p).map Visit.node = (n.visits q).map Visit.node := by
  rw [visits_map, visits_map]

theorem Node.visits_siblings (path : List Ancestor) {n left right : Node}
    {a b : String} {xs ys : List (String × Node)}
    (h : n.childRoles = xs ++ (a, left) :: (b, right) :: ys) :
    ∃ before after, n.visits path = before ++
      (left.visits (⟨n, a⟩ :: path) ++ ⟨right, ⟨n, b⟩ :: path⟩ :: after) := by
  let walk := fun e : String × Node => e.2.visits (⟨n, e.1⟩ :: path)
  refine ⟨⟨n, path⟩ :: xs.flatMap walk,
    right.childRoles.flatMap (fun e => e.2.visits (⟨right, e.1⟩ :: ⟨n, b⟩ :: path)) ++
      ys.flatMap walk, ?_⟩
  rw [visits_eq path n, h, List.flatMap_append, List.flatMap_cons, List.flatMap_cons]
  simp only [walk, visits_eq (⟨n, b⟩ :: path) right, List.cons_append, List.append_assoc]

end Spec.TypeScript.Full
