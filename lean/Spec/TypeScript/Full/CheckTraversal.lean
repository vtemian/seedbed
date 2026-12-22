import Spec.TypeScript.Full.CheckWalk

namespace Spec.TypeScript.Full.Visit

def pushChildren (v : Visit) (rest : List Visit) : List Visit :=
  v.node.childRoles.map (fun e => Visit.mk e.2 (⟨v.node, e.1⟩ :: v.path)) ++ rest

def expansion (work : List Visit) : List Visit :=
  work.flatMap fun v => v.node.visits v.path

theorem expansion_cons (v : Visit) (rest : List Visit) :
    expansion (v :: rest) = v :: expansion (v.pushChildren rest) := by
  obtain ⟨n, path⟩ := v
  unfold expansion pushChildren
  rw [List.flatMap_cons, List.flatMap_append, List.flatMap_map]
  exact congrArg (fun xs => xs ++ expansion rest) (Node.visits_eq path n)

def pending (work : List Visit) : Nat := (expansion work).length

theorem pending_preorder (work : List Visit) :
    pending work = (work.flatMap fun v => v.node.preorder).length := by
  have h : (expansion work).map Visit.node = work.flatMap fun v => v.node.preorder := by
    rw [expansion, List.map_flatMap]
    apply congrArg (fun f : Visit → List Node => work.flatMap f)
    funext v
    exact Node.visits_map v.path v.node
  rw [pending, ← h, List.length_map]

theorem pending_step (v : Visit) (rest : List Visit) :
    pending (v :: rest) = pending (v.pushChildren rest) + 1 := by
  unfold pending
  rw [expansion_cons, List.length_cons]

theorem pending_lt (v : Visit) (rest : List Visit) :
    pending (v.pushChildren rest) < pending (v :: rest) := by
  rw [pending_step]
  exact Nat.lt_succ_self _

def walk (work : List Visit) : List Visit :=
  match work with
  | [] => []
  | v :: rest => v :: walk (v.pushChildren rest)
termination_by pending work
decreasing_by exact pending_lt v rest

theorem walk_eq (work : List Visit) : walk work = expansion work := by
  cases work with
  | nil => simp [walk, expansion]
  | cons v rest =>
    rw [walk, walk_eq (v.pushChildren rest), expansion_cons v rest]
termination_by pending work
decreasing_by exact pending_lt v rest

theorem walk_length (work : List Visit) : (walk work).length = pending work := by
  rw [walk_eq, pending]

theorem walk_append (work rest : List Visit) :
    walk (work ++ rest) = walk work ++ walk rest := by
  simp only [walk_eq, expansion, List.flatMap_append]

theorem walk_restore (v : Visit) (rest : List Visit) :
    walk (v :: rest) = v.node.visits v.path ++ walk rest := by
  simp only [walk_eq, expansion, List.flatMap_cons]

theorem walk_singleton {n : Node} {path : List Ancestor} :
    Visit.walk [⟨n, path⟩] = n.visits path := by
  simp [walk_eq, expansion]

theorem walk_siblings (path : List Ancestor) (rest : List Visit) {n left right : Node}
    {a b : String} {xs ys : List (String × Node)}
    (h : n.childRoles = xs ++ (a, left) :: (b, right) :: ys) :
    ∃ before after, walk (⟨n, path⟩ :: rest) = before ++
      (left.visits (⟨n, a⟩ :: path) ++ ⟨right, ⟨n, b⟩ :: path⟩ :: (after ++ walk rest)) := by
  obtain ⟨before, after, hs⟩ := Node.visits_siblings path h
  refine ⟨before, after, ?_⟩
  simp only [walk_restore, hs, List.append_assoc, List.cons_append]

end Spec.TypeScript.Full.Visit
