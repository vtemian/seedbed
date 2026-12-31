import Spec.PHP.Full.Keywords

namespace Spec.PHP.Full.Keyword

def Bytes (xs : Source) : Prop := ∀ b ∈ xs, b < 256

def pack : Source → Nat
  | [] => 1
  | b :: rest => 256 * pack rest + b

def packed : List (Nat × Nat) := entries.map fun row => (pack row.1, row.2)

def byKey (k : Nat) : Option Nat :=
  (entries.find? fun row => pack row.1 == k).map Prod.snd

def packedCandidate (text : Source) : Nat :=
  if text.length < 2 ∨ 15 < text.length then 262
  else (byKey (pack (text.map lower))).getD 262

variable {xs ys : Source} {id k : Nat}

theorem Bytes.lowered (h : Bytes xs) : Bytes (xs.map lower) := by
  intro b mem
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
  have lt := h c hc
  unfold lower
  split <;> grind

theorem entry_bytes (h : (xs, id) ∈ entries) : Bytes xs := by
  intro b mem
  have range := List.all_eq_true.mp (entry_bounds h).2.2.2.2 b mem
  simp at range
  grind

theorem pack_bound (h : Bytes xs) :
    256 ^ xs.length ≤ pack xs ∧ pack xs < 2 * 256 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons b rest ih =>
    have bounds := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    have byte := h b (by simp)
    rw [List.length_cons, Nat.pow_succ, pack]
    grind

theorem pack_fits (h : Bytes xs) (le : xs.length ≤ 15) : pack xs < 2 ^ 128 := by
  have upper := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < 256) le)
  exact Nat.lt_of_lt_of_le (pack_bound h).2 (Nat.le_trans upper (by decide))

private def unpack (n : Nat) : Source :=
  if _h : n < 256 then [] else n % 256 :: unpack (n / 256)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.lt_of_lt_of_le (by decide : 0 < 256) (Nat.le_of_not_gt _h)) (by decide)

private theorem unpack_pack (h : Bytes xs) : unpack (pack xs) = xs := by
  induction xs with
  | nil => rw [pack, unpack]; rfl
  | cons b rest ih =>
    have valid : Bytes rest := fun c hc => h c (List.mem_cons_of_mem _ hc)
    have lt := h b (by simp)
    have pos := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 256)) (pack_bound valid).1
    have ge : 256 ≤ 256 * pack rest + b :=
      Nat.le_trans (Nat.le_mul_of_pos_right _ pos) (Nat.le_add_right _ _)
    rw [pack, unpack, dite_eq_right (Nat.not_lt_of_ge ge), Nat.mul_add_mod, Nat.mod_eq_of_lt lt,
      Nat.mul_add_div (by decide : 256 > 0), Nat.div_eq_of_lt lt, Nat.add_zero, ih valid]

theorem pack_injective (hx : Bytes xs) (hy : Bytes ys) (eq : pack xs = pack ys) : xs = ys := by
  rw [← unpack_pack hx, eq, unpack_pack hy]

theorem byKey_eq (h : Bytes xs) : byKey (pack xs) = lookup xs := by
  unfold byKey
  cases he : entries.find? (fun row => pack row.1 == pack xs) with
  | none =>
    apply Eq.symm
    cases hit : lookup xs with
    | none => rfl
    | some id =>
      have miss := List.find?_eq_none.mp he _ (lookup_iff.mp hit)
      simp at miss
  | some row =>
    have matchKey := List.find?_some he
    have mem := List.mem_of_find?_eq_some he
    have eq := pack_injective (entry_bytes mem) h (beq_iff_eq.mp matchKey)
    subst xs
    exact (lookup_iff.mpr mem).symm

theorem byKey_iff : byKey k = some id ↔ (k, id) ∈ packed := by
  constructor
  · intro h
    obtain ⟨row, found, rfl⟩ := Option.map_eq_some_iff.mp h
    have matchKey := List.find?_some found
    exact List.mem_map.mpr ⟨row, List.mem_of_find?_eq_some found,
      Prod.ext (beq_iff_eq.mp matchKey) rfl⟩
  · intro h
    obtain ⟨⟨text, n⟩, mem, eq⟩ := List.mem_map.mp h
    cases eq
    rw [byKey_eq (entry_bytes mem)]
    exact lookup_iff.mpr mem

theorem packedCandidate_eq (h : Bytes xs) : packedCandidate xs = candidate xs := by
  unfold packedCandidate
  split
  next outside => exact (outside_width outside).symm
  next => rw [byKey_eq h.lowered]; rfl

example : pack [] = 1 ∧ pack [0] = 256 ∧ pack [0, 0] = 65536 := by decide
example : packedCandidate (bytes "__HALT_COMPILER") = 335 := by decide +kernel
example : packedCandidate [105, 102, 0] = 262 := by decide +kernel

end Spec.PHP.Full.Keyword
