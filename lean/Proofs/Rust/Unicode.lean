import SeedbedRust.Funs
import Spec.Rust.Unicode
open Aeneas Aeneas.Std Result

namespace seedbed_rust.unicode

open Spec.Rust

def intervals (rs : List (U32 × U32)) : List (Nat × Nat) :=
  rs.map fun r => (r.1.val, r.2.val)

def Ordered (rs : List (Nat × Nat)) : Prop :=
  (∀ r ∈ rs, r.1 ≤ r.2) ∧ rs.Pairwise (fun a b => a.2 < b.1)

theorem ordered_of_valid {lo : Nat} {rs : List (Nat × Nat)} (h : validRanges lo rs = true) :
    (∀ r ∈ rs, lo ≤ r.1) ∧ Ordered rs := by
  induction rs generalizing lo with
  | nil => simp [Ordered]
  | cons r rs ih =>
    obtain ⟨a, b⟩ := r
    simp only [validRanges, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨ha, hb⟩, _⟩, _⟩, hr⟩ := h
    obtain ⟨hl, hm, hp⟩ := ih hr
    simp only [Ordered, List.forall_mem_cons, List.pairwise_cons]
    refine ⟨⟨ha, fun r h => ?_⟩, ⟨hb, hm⟩, fun r h => ?_, hp⟩
    all_goals have := hl r h; scalar_tac

def Window (rs : List (Nat × Nat)) (code lo hi : Nat) : Prop :=
  ∀ i (h : i < rs.length), rs[i].1 ≤ code ∧ code ≤ rs[i].2 → lo ≤ i ∧ i < hi

theorem Ordered.locate {rs : List (Nat × Nat)} (t : Ordered rs) (code i : Nat)
    (hi : i < rs.length) (j : Nat) (hj : j < rs.length) (hit : rs[j].1 ≤ code ∧ code ≤ rs[j].2) :
    (code < rs[i].1 → j < i) ∧ (rs[i].2 < code → i < j) := by
  have hw := t.1 rs[i] (List.getElem_mem hi)
  rcases Nat.lt_trichotomy j i with h | rfl | h
  · have := List.pairwise_iff_getElem.mp t.2 j i hj hi h
    scalar_tac
  · scalar_tac
  · have := List.pairwise_iff_getElem.mp t.2 i j hi hj h
    scalar_tac

theorem in_ranges_loop_spec (rs : Slice (U32 × U32)) (code : U32) (lo hi : Usize)
    (t : Ordered (intervals rs.val)) (hl : lo.val ≤ hi.val) (hh : hi.val ≤ rs.length)
    (w : Window (intervals rs.val) code.val lo.val hi.val) :
    in_ranges_loop rs code lo hi ⦃ r => r = inRanges code.val (intervals rs.val) ⦄ := by
  have hlen : (intervals rs.val).length = rs.length := by
    simp only [intervals, List.length_map]
  unfold in_ranges_loop
  split
  · step as ⟨width, hw⟩
    step as ⟨half, hf⟩
    step as ⟨mid, hm⟩
    step as ⟨a, b, hr⟩
    have hml : mid.val < (intervals rs.val).length := by scalar_tac
    have he : (intervals rs.val)[mid.val] = (a.val, b.val) := by
      simp only [intervals, List.getElem_map, ← hr]
    have bound := t.locate code.val mid.val hml
    simp only [he] at bound
    split
    · apply in_ranges_loop_spec rs code lo mid t (by scalar_tac) (by scalar_tac)
      intro j hj hit
      exact ⟨(w j hj hit).1, (bound j hj hit).1 (by scalar_tac)⟩
    · split
      · step as ⟨next, hn⟩
        apply in_ranges_loop_spec rs code next hi t (by scalar_tac) hh
        intro j hj hit
        have := (bound j hj hit).2 (by scalar_tac)
        exact ⟨by scalar_tac, (w j hj hit).2⟩
      · simp only [WP.spec_ok]
        exact (inRanges_iff.mpr ⟨(a.val, b.val), he ▸ List.getElem_mem hml,
          by scalar_tac, by scalar_tac⟩).symm
  · simp only [WP.spec_ok]
    symm
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨r, hr, ha, hb⟩ := inRanges_iff.mp hit
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hr
    have := w j hj (by rw [he]; exact ⟨ha, hb⟩)
    scalar_tac
termination_by hi.val - lo.val
decreasing_by all_goals scalar_decr_tac

theorem in_ranges_spec (rs : Slice (U32 × U32)) (code : U32) (t : Ordered (intervals rs.val)) :
    in_ranges rs code ⦃ r => r = inRanges code.val (intervals rs.val) ⦄ := by
  unfold in_ranges
  apply in_ranges_loop_spec rs code 0#usize _ t (by scalar_tac) (by simp)
  intro i hi _
  simp [intervals] at hi
  simp [hi]

private def selects (xs rs : List (Nat × Nat)) (lo hi : Nat) : Bool :=
  validRanges lo xs && (rs.filter fun r => lo ≤ r.2 && r.1 < hi) == xs

private theorem search_page {rs : List (Nat × Nat)} {lo hi : Nat}
    {page : Slice (U32 × U32)} {code : U32}
    (h : selects (intervals page.val) rs lo hi = true) (hl : lo ≤ code.val) (hh : code.val < hi) :
    in_ranges page code ⦃ r => r = inRanges code.val rs ⦄ := by
  obtain ⟨hv, he⟩ := Bool.and_eq_true_iff.mp h
  apply WP.spec_mono (in_ranges_spec page code (ordered_of_valid hv).2)
  intro r hr
  rw [hr, ← beq_iff_eq.mp he]
  apply Bool.eq_iff_iff.mpr
  simp only [inRanges_iff, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨r, ⟨mem, _⟩, hit⟩
    exact ⟨r, mem, hit⟩
  · rintro ⟨r, mem, ha, hb⟩
    exact ⟨r, ⟨mem, Nat.le_trans hl hb, Nat.lt_of_le_of_lt ha hh⟩, ha, hb⟩

namespace tables

theorem START_spec : (START.val.flatMap fun p => intervals p.val) = xidStartRanges.take 600 := by
  decide +kernel

theorem START_END_spec : intervals START_END.val = xidStartRanges.drop 600 := by decide +kernel

theorem CONTINUE_spec :
    (CONTINUE.val.flatMap fun p => intervals p.val) = xidContinueRanges.take 800 := by
  decide +kernel

theorem CONTINUE_END_spec : intervals CONTINUE_END.val = xidContinueRanges.drop 800 := by
  decide +kernel

@[step]
theorem xid_start_spec (code : U32) : xid_start code ⦃ r => r = xidStart code.val ⦄ := by
  simp only [xid_start, xidStart, lift, Std.bind_ok]
  repeat' split
  all_goals try (step as ⟨page, hp⟩; rw [hp])
  · exact search_page (lo := 0) (hi := 0xB85) (by decide +kernel) (by scalar_tac) (by scalar_tac)
  · exact search_page (lo := 0xB85) (hi := 0x176E) (by decide +kernel) (by scalar_tac) (by scalar_tac)
  · exact search_page (lo := 0x176E) (hi := 0xA610) (by decide +kernel) (by scalar_tac) (by scalar_tac)
  · exact search_page (lo := 0xA610) (hi := 0x104B0) (by decide +kernel) (by scalar_tac) (by scalar_tac)
  · exact search_page (lo := 0x104B0) (hi := 0x11400) (by decide +kernel) (by scalar_tac) (by scalar_tac)
  · exact search_page (lo := 0x11400) (hi := 0x1D4A5) (by decide +kernel) (by scalar_tac) (by scalar_tac)
  · exact search_page (lo := 0x1D4A5) (hi := 2^32) (by decide +kernel) (by scalar_tac) (by scalar_tac)

@[step]
theorem xid_continue_spec (code : U32) :
    xid_continue code ⦃ r => r = xidContinue code.val ⦄ := by
  simp only [xid_continue, xidContinue, lift, Std.bind_ok]
  repeat' split
  all_goals try (step as ⟨page, hp⟩; rw [hp])
  · exact search_page (lo := 0) (hi := 0xAE6) (by decide +kernel) (by scalar_tac) (by scalar_tac)
  · exact search_page (lo := 0xAE6) (hi := 0xF3E) (by decide +kernel) (by scalar_tac) (by scalar_tac)
  · exact search_page (lo := 0xF3E) (hi := 0x1FF6) (by decide +kernel) (by scalar_tac) (by scalar_tac)
  · exact search_page (lo := 0x1FF6) (hi := 0xFB13) (by decide +kernel) (by scalar_tac) (by scalar_tac)
  · exact search_page (lo := 0xFB13) (hi := 0x10B40) (by decide +kernel) (by scalar_tac) (by scalar_tac)
  · exact search_page (lo := 0x10B40) (hi := 0x119A0) (by decide +kernel) (by scalar_tac) (by scalar_tac)
  · exact search_page (lo := 0x119A0) (hi := 0x1D49E) (by decide +kernel) (by scalar_tac) (by scalar_tac)
  · exact search_page (lo := 0x1D49E) (hi := 0x2CEB0) (by decide +kernel) (by scalar_tac) (by scalar_tac)
  · exact search_page (lo := 0x2CEB0) (hi := 2^32) (by decide +kernel) (by scalar_tac) (by scalar_tac)

end tables

end seedbed_rust.unicode
