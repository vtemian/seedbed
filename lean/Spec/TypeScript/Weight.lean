import Spec.TypeScript.Rank

namespace Spec.TypeScript.Initial

def weight (len p : Nat) (r : Rule) : Nat := (len - p) * 10 + rank r

private theorem below {len p n : Nat} (h : len - p < n) (r : Rule) :
    weight len p r < n * 10 := by
  have hr : rank r < 10 := by cases r <;> decide
  have hm := Nat.mul_le_mul_right 10 (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at hm
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr _) hm

theorem weight_lt {len p q : Nat} {s r : Rule} (hle : p ≤ q) (hb : q ≤ len)
    (h : p < q ∨ rank s < rank r) : weight len q s < weight len p r := by
  rcases h with hp | hr
  · have hs := Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hp hb) hp
    exact Nat.lt_of_lt_of_le (below hs s) (Nat.le_add_right _ _)
  · exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right 10 (Nat.sub_le_sub_left hle len)) hr

theorem weight_bound (len p : Nat) (r : Rule) : weight len p r < (len + 1) * 10 :=
  below (Nat.lt_succ_of_le (Nat.sub_le len p)) r

end Spec.TypeScript.Initial
