import Spec.CSS.Selector.Pseudo

namespace Spec.CSS.Selector

def extend (key c : Nat) : Nat :=
  if 0 < key ∧ key < 2 ^ 123 ∧ (c = 45 ∨ 97 ≤ c ∧ c ≤ 122) then
    32 * key + (c - 96)
  else 0

def pack (word : List Nat) : Nat := word.foldl extend 1

def packed : List (Nat × Pseudo) := entries.map fun e => (pack e.1, e.2)

def byKey (k : Nat) : Option Pseudo :=
  (entries.find? fun e => pack e.1 == k).map Prod.snd

private def unpack (n : Nat) : List Nat :=
  if _h : n < 32 then []
  else unpack (n / 32) ++ [if n % 32 = 0 then 45 else n % 32 + 96]
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.lt_of_lt_of_le (by decide : 0 < 32) (Nat.le_of_not_gt _h)) (by decide)

theorem extend_zero (c : Nat) : extend 0 c = 0 := by simp [extend]

theorem extend_bound (key c : Nat) : extend key c < 2 ^ 128 := by
  unfold extend
  split
  next h =>
    have bound : c - 96 < 32 := by rcases h.2.2 with rfl | hc <;> grind
    have top := Nat.mul_le_mul_left 32 h.2.1
    rw [Nat.mul_succ] at top
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left bound _) (Nat.le_trans top (by decide))
  · decide

private theorem unpack_extend {key c : Nat} (ok : extend key c ≠ 0) :
    unpack (extend key c) = unpack key ++ [c] := by
  unfold extend at ok ⊢
  split
  next h =>
    have bound : c - 96 < 32 := by rcases h.2.2 with rfl | hc <;> grind
    have ge : 32 ≤ 32 * key + (c - 96) :=
      Nat.le_trans (Nat.le_mul_of_pos_right _ h.1) (Nat.le_add_right _ _)
    rw [unpack, dite_eq_right (Nat.not_lt_of_ge ge), Nat.mul_add_div (by decide : 0 < 32),
      Nat.div_eq_of_lt bound, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt bound]
    rcases h.2.2 with rfl | hc
    · rfl
    · rw [ite_eq_right (Nat.ne_of_gt (Nat.sub_pos_of_lt hc.1)), Nat.sub_add_cancel (Nat.le_of_lt hc.1)]
  next h => exact False.elim (ok (ite_eq_right h))

theorem fold_zero (word : List Nat) : word.foldl extend 0 = 0 := by
  induction word <;> simp_all [extend_zero]

private theorem unpack_fold {word : List Nat} {n : Nat} (ok : word.foldl extend n ≠ 0) :
    unpack (word.foldl extend n) = unpack n ++ word := by
  induction word generalizing n with
  | nil => simp
  | cons c rest ih =>
    rw [List.foldl_cons] at ok ⊢
    have more : extend n c ≠ 0 := fun h => ok (by rw [h, fold_zero])
    rw [ih ok, unpack_extend more, List.append_assoc]
    rfl

theorem entry_nonzero {word : List Nat} {r : Pseudo} (h : (word, r) ∈ entries) :
    pack word ≠ 0 := by
  have ok : entries.all (fun e => pack e.1 != 0) = true := by decide +kernel
  exact bne_iff_ne.mp (List.all_eq_true.mp ok _ h)

theorem pack_exact {word : List Nat} {r : Pseudo} (h : (word, r) ∈ entries) (xs : List Nat) :
    pack word = pack xs ↔ word = xs := by
  constructor
  · intro eq
    have hw := entry_nonzero h
    have hx : pack xs ≠ 0 := eq ▸ hw
    have same := congrArg unpack eq
    unfold pack at same
    rw [unpack_fold hw, unpack_fold hx] at same
    exact List.append_cancel_left same
  · exact congrArg pack

theorem byKey_eq (xs : List Nat) : byKey (pack xs) = lookup xs := by
  unfold byKey
  cases he : entries.find? (fun row => pack row.1 == pack xs) with
  | none =>
    apply Eq.symm
    cases hit : lookup xs with
    | none => rfl
    | some r =>
      have miss := List.find?_eq_none.mp he _ (lookup_iff.mp hit)
      simp at miss
  | some row =>
    have mem := List.mem_of_find?_eq_some he
    have same := List.find?_some he
    have eq := (pack_exact mem xs).mp (beq_iff_eq.mp same)
    subst xs
    exact (lookup_iff.mpr mem).symm

theorem byKey_iff {k : Nat} {r : Pseudo} : byKey k = some r ↔ (k, r) ∈ packed := by
  constructor
  · intro h
    obtain ⟨row, found, rfl⟩ := Option.map_eq_some_iff.mp h
    have same := List.find?_some found
    exact List.mem_map.mpr ⟨row, List.mem_of_find?_eq_some found, Prod.ext (beq_iff_eq.mp same) rfl⟩
  · intro h
    obtain ⟨⟨text, role⟩, mem, eq⟩ := List.mem_map.mp h
    cases eq
    rw [byKey_eq, lookup_iff]
    exact mem

theorem byKey_zero : byKey 0 = none := by decide +kernel

example : pack (codes "file-selector-button") ≠ 0 := by decide +kernel
example : pack (codes "abcdefghijklmnopqrstuvwxyz") = 0 := by decide +kernel
example : pack [45, 0x212A] = 0 := by decide +kernel
example : pack (codes "-is") ≠ pack (codes "is") := by decide +kernel

end Spec.CSS.Selector
