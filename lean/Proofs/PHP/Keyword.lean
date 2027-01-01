import Proofs.PHP.Source
import Spec.PHP.Full.KeywordKey
open Aeneas Aeneas.Std Result

namespace seedbed_php.keyword

open Spec.PHP.Full

def rows (table : List (U128 × U16)) := table.map fun row => (row.1.val, row.2.val)

def Valid (rs : List (Nat × Nat)) : Prop :=
  rs.Pairwise (fun a b => a.1 < b.1) ∧ rs.Perm Keyword.packed

theorem table_valid : Valid (rows keywords.KEYWORDS.val) := by
  constructor
  · decide +kernel
  · apply List.isPerm_iff.mp
    decide +kernel

private theorem bracket {rs : List (Nat × Nat)} (ht : Valid rs) (i : Nat) (hi : i < rs.length)
    {j : Nat} (hj : j < rs.length) {k : Nat} (hit : rs[j].1 = k) :
    (k < rs[i].1 → j < i) ∧ (rs[i].1 < k → i < j) := by
  rcases Nat.lt_trichotomy j i with lt | rfl | gt
  · have := List.pairwise_iff_getElem.mp ht.1 j i hj hi lt
    scalar_tac
  · scalar_tac
  · have := List.pairwise_iff_getElem.mp ht.1 i j hi hj gt
    scalar_tac

private theorem lookup_loop_spec (table : Slice (U128 × U16)) (key : U128) (low high : Usize)
    (ht : Valid (rows table.val)) (lo : low.val ≤ high.val) (hi : high.val ≤ table.length)
    (inside : ∀ i (h : i < (rows table.val).length),
      (rows table.val)[i].1 = key.val → low.val ≤ i ∧ i < high.val) :
    lookup_loop table key low high ⦃ r => r.val = (Keyword.byKey key.val).getD 262 ⦄ := by
  have len : (rows table.val).length = table.length := by simp only [rows, List.length_map]
  unfold lookup_loop
  split
  · step as ⟨dist, hd⟩
    step as ⟨half, hh⟩
    step as ⟨mid, hm⟩
    step as ⟨entry, hp⟩
    obtain ⟨k, id⟩ := entry
    have bound : mid.val < (rows table.val).length := by scalar_tac
    have row : (rows table.val)[mid.val] = (k.val, id.val) := by
      simp only [rows, List.getElem_map, ← hp]
    change (if k = key then ok id else if key < k then lookup_loop table key low mid else do
      let next ← mid + 1#usize
      lookup_loop table key next high) ⦃ r => r.val = (Keyword.byKey key.val).getD 262 ⦄
    split
    next eq =>
      subst k
      have mem : (key.val, id.val) ∈ Keyword.packed := ht.2.mem_iff.mp (row ▸ List.getElem_mem bound)
      simp [Keyword.byKey_iff.mpr mem]
    have sides := @bracket _ ht mid.val bound
    simp only [row] at sides
    split
    · apply lookup_loop_spec table key low mid ht (by scalar_tac) (by scalar_tac)
      intro j hj hit
      exact ⟨(inside j hj hit).1, (sides hj hit).1 (by scalar_tac)⟩
    · step as ⟨next, hn⟩
      apply lookup_loop_spec table key next high ht (by scalar_tac) hi
      intro j hj hit
      have := (sides hj hit).2 (by scalar_tac)
      exact ⟨by scalar_tac, (inside j hj hit).2⟩
  · cases h : Keyword.byKey key.val with
    | none => simp
    | some id =>
      obtain ⟨j, hj, hjp⟩ := List.mem_iff_getElem.mp (ht.2.mem_iff.mpr (Keyword.byKey_iff.mp h))
      have := inside j hj (congrArg Prod.fst hjp)
      scalar_tac
termination_by high.val - low.val
decreasing_by all_goals scalar_decr_tac

theorem lookup_spec (table : Slice (U128 × U16)) (key : U128) (ht : Valid (rows table.val)) :
    lookup table key ⦃ r => r.val = (Keyword.byKey key.val).getD 262 ⦄ := by
  unfold lookup
  apply lookup_loop_spec table key 0#usize _ ht (by scalar_tac) (by simp)
  intro i hi _
  simp [rows] at hi
  simp [hi]

theorem source_bytes (src : Slice U8) : Keyword.Bytes (specSource src) := by
  intro b mem
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp mem
  scalar_tac

@[step]
theorem lower_spec (b : U8) : lower b ⦃ r => r.val = Keyword.lower b.val ⦄ := by
  unfold lower Keyword.lower
  split
  · split
    · rw [ite_eq_left (by scalar_tac)]
      step as ⟨r, hr⟩
      exact hr
    · simp [show ¬ b.val ≤ 90 by scalar_tac]
  · simp [show ¬ 65 ≤ b.val by scalar_tac]

private theorem pack_loop_spec (src : Slice U8) (key : U128) (i : Usize)
    (le : src.length ≤ 15) (hi : i.val ≤ src.length)
    (acc : key.val = Keyword.pack (((specSource src).drop i.val).map Keyword.lower)) :
    pack_loop src key i ⦃ r => r.val = Keyword.pack ((specSource src).map Keyword.lower) ⦄ := by
  have len : (specSource src).length = src.length := by simp [specSource]
  unfold pack_loop
  split
  · have small : key.val < 2 * 256 ^ 14 := by
      have valid : Keyword.Bytes ((specSource src).drop i.val) :=
        fun b mem => source_bytes src b (List.mem_of_mem_drop mem)
      rw [acc]
      apply Nat.lt_of_lt_of_le (Keyword.pack_bound valid.lowered).2
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right (by decide)
      rw [List.length_map, List.length_drop]
      scalar_tac
    step as ⟨prev, hp⟩
    step as ⟨wide, hw⟩
    step as ⟨byte, hb⟩
    step as ⟨folded, hf⟩
    simp only [lift, bind_ok]
    have cast := core.convert.num.FromU128U8.from_val_eq folded
    step as ⟨next, hn⟩
    apply pack_loop_spec src next prev le (by scalar_tac)
    have room : prev.val < (specSource src).length := by scalar_tac
    have b : (specSource src)[prev.val] = byte.val := by simp [specSource, hb]
    rw [List.drop_eq_getElem_cons room, b, show prev.val + 1 = i.val by scalar_tac,
      List.map_cons, Keyword.pack, ← acc, ← hf, hn, hw, cast]
  · have zero : i.val = 0 := by scalar_tac
    simpa [zero] using acc
termination_by i.val
decreasing_by scalar_tac

@[step]
theorem pack_spec (src : Slice U8) (le : src.length ≤ 15) :
    pack src ⦃ r => r.val = Keyword.pack ((specSource src).map Keyword.lower) ⦄ := by
  unfold pack
  apply pack_loop_spec src 1#u128 _ le (by simp)
  simp [specSource, Keyword.pack]

@[step]
theorem keyword_candidate_spec (src : Slice U8) :
    keyword_candidate src ⦃ r => r.val = Keyword.candidate (specSource src) ⦄ := by
  unfold keyword_candidate
  have len : (specSource src).length = src.length := by simp [specSource]
  rw [← Keyword.packedCandidate_eq (source_bytes src), Keyword.packedCandidate]
  dsimp only
  split
  · rw [ite_eq_left (by scalar_tac)]
    simp
  split
  · rw [ite_eq_left (by scalar_tac)]
    simp
  rw [ite_eq_right (by scalar_tac)]
  simp only [lift, Std.bind_ok]
  step as ⟨k, hk⟩
  rw [← hk]
  apply lookup_spec
  rw [Array.val_to_slice]
  exact table_valid

end seedbed_php.keyword
