import Spec.TypeScript.Full.CheckRoleSlots
import Spec.TypeScript.Full.CheckRoles

namespace Spec.TypeScript.Full.CheckView

private theorem index_unique {xs : List String} (unique : xs.Nodup) {i j : Nat} {s : String}
    (l : xs[i]? = some s) (r : xs[j]? = some s) : i = j := by
  induction xs generalizing i j with
  | nil => simp at l
  | cons x xs ih =>
    rw [List.nodup_cons] at unique
    cases i <;> cases j <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at l r
    · rfl
    · subst s
      exact False.elim (unique.1 (List.mem_iff_getElem?.mpr ⟨_, r⟩))
    · subst s
      exact False.elim (unique.1 (List.mem_iff_getElem?.mpr ⟨_, l⟩))
    · exact congrArg Nat.succ (ih unique.2 l r)

theorem role_injective {i j : Nat} {s : String} (l : roleKey i = some s)
    (r : roleKey j = some s) : i = j :=
  index_unique unique_roles l r

theorem role_at {n : Node} {k : Nat} {c : Cell} (atSlot : (fields n)[k]? = some c) :
    (n.kind.layout.map Slot.name)[k]? = some c.role := by
  rw [← fields_roles, List.getElem?_map, atSlot]
  rfl

theorem role_end {n : Node} {k : Nat} {role : String} (endAt : (fields n)[k]? = none)
    (earlier : ∀ i < k, (n.kind.layout.map Slot.name)[i]? ≠ some role) :
    role ∉ n.kind.layout.map Slot.name := by
  intro present
  obtain ⟨i, got⟩ := List.mem_iff_getElem?.mp present
  apply earlier i _ got
  obtain ⟨_, slot⟩ := located_slot got
  obtain ⟨before, _⟩ := List.getElem?_eq_some_iff.mp slot
  exact Nat.lt_of_lt_of_le before (List.getElem?_eq_none_iff.mp endAt)

end Spec.TypeScript.Full.CheckView
