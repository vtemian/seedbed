import Spec.CSS.Row

namespace Spec.CSS

def BodyPrefix (rows : List Row) (size stop : Nat) : Prop :=
  stop ≤ rows.length ∧ ∀ i n, i < stop → rows[i]? = some n →
    BodyRow rows size i n ∧ Forest rows n.first i

theorem BodyPrefix.empty (rows : List Row) (size : Nat) : BodyPrefix rows size 0 :=
  ⟨Nat.zero_le _, fun i _ lt => False.elim (Nat.not_lt_zero i lt)⟩

theorem BodyPrefix.layout {rows : List Row} {size stop : Nat} (h : BodyPrefix rows size stop) :
    Layout rows stop := by
  intro i n lt found
  obtain ⟨valid, children⟩ := h.2 i n lt found
  exact ⟨valid.1, children⟩

theorem BodyPrefix.step {rows : List Row} {size i : Nat} {n : Row} (h : BodyPrefix rows size i)
    (hit : rows[i]? = some n) (valid : BodyRow rows size i n) (inside : Forest rows n.first i) :
    BodyPrefix rows size (i + 1) := by
  refine ⟨(List.getElem?_eq_some_iff.mp hit).choose, ?_⟩
  intro j m live found
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ live) with rfl | lt
  · cases Option.some.inj (hit.symm.trans found)
    exact ⟨valid, inside⟩
  · exact h.2 j m lt found

end Spec.CSS
