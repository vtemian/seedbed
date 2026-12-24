import Spec.TypeScript.Full.CheckPredicate

namespace Spec.TypeScript.Full.Predicate

def keep (a : Ancestor) : Bool :=
  (a.parent.kind.bindingPattern && a.role == "elements") ||
    (a.parent.kind == .bindingElement && a.role == "name")

def matchesKey (src : Source) (key : List Nat) (v : Visit) : Bool :=
  v.node.decodedName src == some key && v.path.all keep

def binds (src : Source) (key : List Nat) (n : Node) : Bool :=
  (n.visits []).any (matchesKey src key)

def children (src : Source) (key : List Nat) (elements : Bool)
    (xs : List (String × Node)) : Bool :=
  xs.any fun e => (e.1 == (if elements then "elements" else "name")) && binds src key e.2

private theorem congr_flat {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ a ∈ xs, f a = g a) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a (.head _), ih (fun b m => h b (.tail a m))]

private theorem extend (n : Node) (p q : List Ancestor) :
    n.visits (p ++ q) = (n.visits p).map (fun v => ⟨v.node, v.path ++ q⟩) := by
  rw [Node.visits_eq, Node.visits_eq p, List.map_cons, List.map_flatMap]
  apply congrArg (List.cons _)
  apply congr_flat
  intro e mem
  exact extend e.2 (⟨n,e.1⟩ :: p) q
termination_by sizeOf n
decreasing_by exact Node.role_lt mem

private theorem below (src : Source) (key : List Nat) (n : Node) (a : Ancestor) :
    (n.visits [a]).any (matchesKey src key) = (keep a && binds src key n) := by
  rw [show n.visits [a] = _ from extend n [] [a]]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_map, matchesKey, List.all_append, List.all_cons,
    List.all_nil, Bool.and_true, Bool.and_eq_true, binds]
  constructor
  · rintro ⟨v, ⟨u, h, rfl⟩, eq, ok, good⟩
    exact ⟨good, u, h, eq, ok⟩
  · rintro ⟨good, u, h, eq, ok⟩
    exact ⟨_, ⟨u, h, rfl⟩, eq, ok, good⟩

private theorem unfold_children (src : Source) (key : List Nat) (n : Node)
    (xs : List (String × Node)) :
    (xs.flatMap fun e => e.2.visits [⟨n,e.1⟩]).any (matchesKey src key) =
      xs.any (fun e => keep ⟨n,e.1⟩ && binds src key e.2) := by
  induction xs with
  | nil => rfl
  | cons e xs ih => rw [List.flatMap_cons, List.any_append, below, ih, List.any_cons]

private theorem none_pass (src : Source) (key : List Nat) (n : Node)
    (pattern : n.kind.bindingPattern = false) (element : (n.kind == .bindingElement) = false) :
    (n.childRoles.any fun e => keep ⟨n,e.1⟩ && binds src key e.2) = false := by
  simp [keep, pattern, element]

theorem binds_eq (src : Source) (key : List Nat) (n : Node) :
    binds src key n =
      if n.decodedName src == some key then true
      else if n.kind.bindingPattern then children src key true n.childRoles
      else if n.kind == .bindingElement then children src key false n.childRoles
      else false := by
  rw [binds, Node.visits_eq, List.any_cons, unfold_children]
  simp only [matchesKey, List.all_nil, Bool.and_true]
  cases n.decodedName src == some key with
  | true => rfl
  | false =>
    cases pat : n.kind.bindingPattern with
    | true =>
      have ne : (n.kind == .bindingElement) = false := by
        by_cases on : n.kind = .bindingElement
        · rw [on] at pat
          contradiction
        exact beq_eq_false_iff_ne.mpr on
      simp only [children, keep, pat, ne, Bool.true_and, Bool.false_and, Bool.or_false,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    | false =>
      cases elem : n.kind == .bindingElement with
      | true =>
        simp only [children, keep, pat, elem, Bool.true_and, Bool.false_and, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte]
      | false => exact none_pass src key n pat elem

theorem binding_eq (src : Source) (key : List Nat) (p : Node) :
    bindsElement src key p = (p.atRole "name").any
      (fun name => name.kind.bindingPattern && binds src key name) := rfl

end Spec.TypeScript.Full.Predicate
