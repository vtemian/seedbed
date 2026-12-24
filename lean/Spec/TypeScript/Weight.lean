import Spec.TypeScript.Rank

namespace Spec.TypeScript.Initial

def weight (d : Ranks) (len p : Nat) (r : Rule) : Nat := (len - p) * d.levels + d.rank r

private theorem below (d : Ranks) {len p n : Nat} (h : len - p < n) (r : Rule) :
    weight d len p r < n * d.levels := by
  have hm := Nat.mul_le_mul_right d.levels (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at hm
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d.bound r) _) hm

theorem weight_lt (d : Ranks) {len p q : Nat} {s r : Rule} (hle : p ≤ q) (hb : q ≤ len)
    (h : p < q ∨ d.rank s < d.rank r) : weight d len q s < weight d len p r := by
  rcases h with hp | hr
  · have hs := Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hp hb) hp
    exact Nat.lt_of_lt_of_le (below d hs s) (Nat.le_add_right _ _)
  · exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right d.levels (Nat.sub_le_sub_left hle len)) hr

theorem weight_bound (d : Ranks) (len p : Nat) (r : Rule) :
    weight d len p r < (len + 1) * d.levels :=
  below d (Nat.lt_succ_of_le (Nat.sub_le len p)) r

def Ranks.fuel (d : Ranks) (src : Source) : Nat := (src.length + 1) * d.levels

theorem Ranks.enough (d : Ranks) (src : Source) (p : Nat) (r : Rule) :
    weight d src.length p r < d.fuel src :=
  weight_bound d src.length p r

end Spec.TypeScript.Initial
