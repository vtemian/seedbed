import SeedbedTypeScript.Funs
import Spec.TypeScript.Lexical.Unicode
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.identifier

open Spec.TypeScript

def Table (rs : List (Nat × Nat)) : Prop :=
  (∀ r ∈ rs, r.1 ≤ r.2) ∧ rs.Pairwise (fun a b => a.2 < b.1)

theorem table_of_valid {lo : Nat} {rs : List (Nat × Nat)} (h : validRanges lo rs = true) :
    (∀ r ∈ rs, lo ≤ r.1) ∧ Table rs := by
  induction rs generalizing lo with
  | nil => simp [Table]
  | cons r rs ih =>
    obtain ⟨a, b⟩ := r
    simp only [validRanges, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨ha, hb⟩, _⟩, _⟩, hr⟩ := h
    obtain ⟨hl, hm, hp⟩ := ih hr
    simp only [Table, List.forall_mem_cons, List.pairwise_cons]
    refine ⟨⟨ha, fun r h => ?_⟩, ⟨hb, hm⟩, fun r h => ?_, hp⟩
    all_goals have := hl r h; scalar_tac

theorem Table.bracket {rs : List (Nat × Nat)} (t : Table rs) (code : Nat) (i : Nat) (hi : i < rs.length)
    (j : Nat) (hj : j < rs.length) (hit : rs[j].1 ≤ code ∧ code ≤ rs[j].2) :
    (code < rs[i].1 → j < i) ∧ (rs[i].2 < code → i < j) := by
  have hw := t.1 rs[i] (List.getElem_mem hi)
  rcases Nat.lt_trichotomy j i with h | rfl | h
  · have := List.pairwise_iff_getElem.mp t.2 j i hj hi h
    scalar_tac
  · scalar_tac
  · have := List.pairwise_iff_getElem.mp t.2 i j hi hj h
    scalar_tac

def natRanges (rs : List (U32 × U32)) : List (Nat × Nat) := rs.map fun r => (r.1.val, r.2.val)

theorem in_ranges_loop_spec (ranges : Slice (U32 × U32)) (code : U32) (low high : Usize)
    (ht : Table (natRanges ranges.val)) (h1 : low.val ≤ high.val) (h2 : high.val ≤ ranges.length)
    (inside : ∀ i (hi : i < (natRanges ranges.val).length),
      (natRanges ranges.val)[i].1 ≤ code.val ∧ code.val ≤ (natRanges ranges.val)[i].2 →
      low.val ≤ i ∧ i < high.val) :
    in_ranges_loop ranges code low high ⦃ r => r = inRanges code.val (natRanges ranges.val) ⦄ := by
  have hlen : (natRanges ranges.val).length = ranges.length := by
    simp only [natRanges, List.length_map]
  unfold in_ranges_loop
  split
  · step as ⟨i, hi⟩
    step as ⟨half, hh⟩
    step as ⟨mid, hm⟩
    step as ⟨a, z, hp⟩
    have hml : mid.val < (natRanges ranges.val).length := by scalar_tac
    have hpm : (natRanges ranges.val)[mid.val] = (a.val, z.val) := by
      simp only [natRanges, List.getElem_map, ← hp]
    have bound := ht.bracket code.val mid.val hml
    simp only [hpm] at bound
    split
    · apply in_ranges_loop_spec ranges code low mid ht (by scalar_tac) (by scalar_tac)
      intro j hj hit
      exact ⟨(inside j hj hit).1, (bound j hj hit).1 (by scalar_tac)⟩
    · split
      · step as ⟨low1, hl1⟩
        apply in_ranges_loop_spec ranges code low1 high ht (by scalar_tac) h2
        intro j hj hit
        have := (bound j hj hit).2 (by scalar_tac)
        exact ⟨by scalar_tac, (inside j hj hit).2⟩
      · simp only [WP.spec_ok]
        symm
        simp only [inRanges, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨(a.val, z.val), hpm ▸ List.getElem_mem hml, by scalar_tac, by scalar_tac⟩
  · simp only [WP.spec_ok]
    symm
    simp only [inRanges, List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, not_and]
    rintro ⟨a, b⟩ hr ha hb
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.1 hr
    have := inside j hj (by rw [he]; exact ⟨ha, hb⟩)
    scalar_tac
termination_by high.val - low.val
decreasing_by all_goals scalar_decr_tac

theorem in_ranges_spec (ranges : Slice (U32 × U32)) (code : U32)
    (ht : Table (natRanges ranges.val)) :
    in_ranges ranges code ⦃ r => r = inRanges code.val (natRanges ranges.val) ⦄ := by
  unfold in_ranges
  apply in_ranges_loop_spec ranges code 0#usize _ ht (by scalar_tac) (by simp)
  intro i hi _
  simp [natRanges] at hi
  simp [hi]

def Selects (rs xs : List (Nat × Nat)) (lo hi : Nat) : Bool :=
  validRanges lo xs && (rs.filter fun r => lo ≤ r.2 && r.1 < hi) == xs

theorem Selects.correct {rs xs : List (Nat × Nat)} {lo hi code : Nat}
    (h : Selects rs xs lo hi = true) (hlo : lo ≤ code) (hhi : code < hi) :
    Table xs ∧ inRanges code xs = inRanges code rs := by
  obtain ⟨hv, he⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨(table_of_valid hv).2, ?_⟩
  rw [← beq_iff_eq.mp he]
  apply Bool.eq_iff_iff.mpr
  simp only [inRanges, List.any_eq_true, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨r, ⟨hr, _⟩, hit⟩
    exact ⟨r, hr, hit⟩
  · rintro ⟨⟨a, b⟩, hr, ha, hb⟩
    exact ⟨(a, b), ⟨hr, Nat.le_trans hlo hb, Nat.lt_of_le_of_lt ha hhi⟩, ha, hb⟩

end seedbed_typescript.scanner.identifier
