import Spec.TypeScript.Full.CheckSlots

namespace Spec.TypeScript.Full.CheckView

def matching (role : String) (cs : List Cell) : List Node :=
  (cs.flatMap Cell.edges).filterMap fun p => if p.1 == role then some p.2 else none

private theorem matching_map (r key : String) (ns : List Node) :
    ((ns.map (Prod.mk key)).filterMap fun p => if p.1 == r then some p.2 else none) =
      if key == r then ns else [] := by
  induction ns with
  | nil => simp
  | cons n rest ih =>
    rw [List.map_cons, List.filterMap_cons, ih]
    cases key == r <;> simp only [Bool.false_eq_true, ↓reduceIte]

private theorem matching_cons (r : String) (x : Cell) (cs : List Cell) :
    matching r (x :: cs) =
      (if x.role == r then x.value.children else []) ++ matching r cs := by
  rw [matching, List.flatMap_cons, List.filterMap_append, Cell.edges, matching_map]
  rfl

private theorem missing (r : String) (cs : List Cell) (absent : r ∉ cs.map Cell.role) :
    matching r cs = [] ∧ lists r cs = none := by
  induction cs with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    obtain ⟨children, items⟩ := ih absent.2
    have ne : c.role ≠ r := Ne.symm absent.1
    rw [matching_cons, beq_eq_false_iff_ne.mpr ne, children]
    refine ⟨rfl, ?_⟩
    obtain ⟨key, v⟩ := c
    change key ≠ r at ne
    cases v <;> simp [lists, ne, items]

theorem absence (n : Node) (role : String) (off : role ∉ n.kind.layout.map Slot.name) :
    n.childrenAt role = [] ∧ n.itemsAt role = none := by
  rw [← children_at, ← items_at]
  exact missing role (fields n) (by rwa [fields_roles])

private theorem located {cs : List Cell} {cell : Cell}
    (nodup : (cs.map Cell.role).Nodup) (found : cell ∈ cs) :
    matching cell.role cs = cell.value.children ∧ lists cell.role cs = cell.items := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    rw [List.map_cons, List.nodup_cons] at nodup
    rw [List.mem_cons] at found
    rcases found with atHead | tail
    · subst cell
      obtain ⟨children, items⟩ := missing _ _ nodup.1
      rw [matching_cons, children, List.append_nil]
      refine ⟨by simp, ?_⟩
      obtain ⟨key, v⟩ := c
      change lists key cs = none at items
      cases v <;> simp [lists, Cell.items, items]
    · have ne : c.role ≠ cell.role := by
        intro same
        exact nodup.1 (List.mem_map.mpr ⟨cell, tail, same.symm⟩)
      obtain ⟨left, right⟩ := ih nodup.2 tail
      rw [matching_cons, beq_eq_false_iff_ne.mpr ne, left]
      refine ⟨rfl, ?_⟩
      obtain ⟨key, v⟩ := c
      change key ≠ cell.role at ne
      cases v <;> simp [lists, ne, right]

theorem lookup {n : Node} {k : Nat} {cell : Cell} (atSlot : (fields n)[k]? = some cell) :
    n.childrenAt cell.role = cell.value.children ∧ n.itemsAt cell.role = cell.items := by
  rw [← children_at, ← items_at]
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp atSlot
  exact located (unique n) (List.getElem_mem hi)

private theorem firstMatch (role : String) (xs : List (String × Node)) :
    ((xs.find? (fun p => p.1 == role)).map Prod.snd) =
      (xs.filterMap (fun p => if p.1 == role then some p.2 else none)).head? := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [List.find?_cons, List.filterMap_cons]
    cases p.1 == role <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ih
    · rfl

theorem atRole_eq (n : Node) (role : String) : n.atRole role = (n.childrenAt role).head? :=
  firstMatch role n.childRoles

end Spec.TypeScript.Full.CheckView
