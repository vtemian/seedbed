import Spec.TypeScript.Full.CheckSlots

namespace Spec.TypeScript.Full.CheckView

def remaining (i : Nat) : List Cell → List (String × Node)
  | [] => []
  | c :: tail => ((c.value.children.drop i).map (Prod.mk c.role)) ++ tail.flatMap Cell.edges

def pending (n : Node) (k i : Nat) := remaining i ((fields n).drop k)

theorem remaining_zero (xs : List Cell) : remaining 0 xs = xs.flatMap Cell.edges := by
  cases xs <;> rfl

theorem initial (n : Node) : pending n 0 0 = n.childRoles := by
  rw [pending, List.drop_zero, remaining_zero, fields_order]

private theorem drop_at {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : xs.drop i = x :: xs.drop (i + 1) := by
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp h
  rw [← hx, List.drop_eq_getElem_cons hi]

private theorem drop_end {α : Type} {xs : List α} {i : Nat}
    (h : xs[i]? = none) : xs.drop i = [] :=
  List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp h)

theorem done {n : Node} {k : Nat} (i : Nat) (h : (fields n)[k]? = none) :
    pending n k i = [] := by
  rw [pending, drop_end h]
  rfl

theorem skip {n : Node} {k i : Nat} {c : Cell}
    (h : (fields n)[k]? = some c) (empty : c.value.children[i]? = none) :
    pending n k i = pending n (k + 1) 0 := by
  rw [pending, drop_at h, remaining, drop_end empty, pending, remaining_zero]
  rfl

theorem take {n child : Node} {k i : Nat} {c : Cell}
    (h : (fields n)[k]? = some c) (found : c.value.children[i]? = some child) :
    pending n k i = (c.role, child) :: pending n k (i + 1) := by
  rw [pending, pending, drop_at h, remaining, remaining, drop_at found]
  rfl

theorem next_slot {n : Node} {k : Nat} {c : Cell} (h : (fields n)[k]? = some c) :
    k < (fields n).length ∧ k < 32 := by
  have lt := (List.getElem?_eq_some_iff.mp h).1
  exact ⟨lt, Nat.lt_of_lt_of_le lt (small n)⟩

end Spec.TypeScript.Full.CheckView
