import Proofs.Lexical.Xid

namespace XidCertificate

open Proofs.Lexical

abbrev Ranges := List (Nat × Nat)

def ordered (lo : Nat) : Ranges → Bool
  | [] => true
  | r :: rs => lo ≤ r.1 && r.1 ≤ r.2 && ordered (r.2 + 1) rs

theorem ordered_spec (lo : Nat) (rs : Ranges) (h : ordered lo rs = true) :
    (∀ s ∈ rs, lo ≤ s.1) ∧ rs.Pairwise (fun r s => r.2 < s.1) := by
  induction rs generalizing lo with
  | nil => simp
  | cons r rs ih =>
    simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl, hr⟩, ht⟩ := h
    obtain ⟨hb, hp⟩ := ih (r.2 + 1) ht
    refine ⟨?_, List.pairwise_cons.mpr ⟨hb, hp⟩⟩
    intro s hs
    rcases List.mem_cons.mp hs with e | hm
    · exact e.symm ▸ hl
    · exact Nat.le_trans (Nat.le_trans hl hr) (Nat.le_of_lt (hb s hm))

theorem certify (lo hi : Nat) (rs : Ranges) (hf : fits lo hi rs = true)
    (ho : ordered lo rs = true) :
    fits lo hi rs = true ∧ rs.Pairwise (fun r s => r.2 < s.1) :=
  ⟨hf, (ordered_spec lo rs ho).2⟩

def inside (s r : Nat × Nat) : Bool := s.1 ≤ r.1 && r.2 ≤ s.2

def covered : Ranges → Ranges → Bool
  | [], rs => rs.isEmpty
  | s :: ss, rs => covered ss (rs.dropWhile (inside s))

theorem keep (rs : Ranges) (r s : Nat × Nat) (hm : r ∈ rs) (hn : ¬ inside s r = true) :
    r ∈ rs.dropWhile (inside s) := by
  induction rs with
  | nil => cases hm
  | cons x xs ih =>
    by_cases h : inside s x = true
    · rw [List.dropWhile_cons_of_pos h]
      rcases List.mem_cons.mp hm with e | ht
      · exact (hn (e.symm ▸ h)).elim
      · exact ih ht
    · rw [List.dropWhile_cons_of_neg h]
      exact hm

theorem covered_spec (ss rs : Ranges) (h : covered ss rs = true) :
    ∀ r ∈ rs, ∃ s ∈ ss, inside s r = true := by
  induction ss generalizing rs with
  | nil =>
    cases rs with
    | nil => simp
    | cons => cases h
  | cons s ss ih =>
    intro r hm
    by_cases hr : inside s r = true
    · exact ⟨s, List.mem_cons_self, hr⟩
    · obtain ⟨x, hx, hi⟩ := ih _ h r (keep rs r s hm hr)
      exact ⟨x, List.mem_cons_of_mem _ hx, hi⟩

open Spec.Lexical

theorem adjacent (a b rs : Ranges) (h : covered (a ++ b) rs = true)
    (hs : ∀ s ∈ a ++ b, s ∈ xid_continue_ranges) :
    rs.all (fun r => xid_continue_ranges.any (fun s => s.1 ≤ r.1 && r.2 ≤ s.2)) = true := by
  simp only [List.all_eq_true, List.any_eq_true]
  intro r hr
  obtain ⟨s, hm, hi⟩ := covered_spec _ _ h r hr
  exact ⟨s, hs s hm, hi⟩

end XidCertificate

namespace TrOv.Spec.Lexical

open XidCertificate _root_.Spec.Lexical seedbed_python.lexer.xid

theorem start_0._proof_1_1 : type_of% @_root_.Spec.Lexical.start_0 := by
  apply certify <;> decide +kernel

theorem start_1._proof_1_1 : type_of% @_root_.Spec.Lexical.start_1 := by
  apply certify <;> decide +kernel

theorem start_2._proof_1_1 : type_of% @_root_.Spec.Lexical.start_2 := by
  apply certify <;> decide +kernel

theorem start_3._proof_1_1 : type_of% @_root_.Spec.Lexical.start_3 := by
  apply certify <;> decide +kernel

theorem start_4._proof_1_1 : type_of% @_root_.Spec.Lexical.start_4 := by
  apply certify <;> decide +kernel

theorem start_5._proof_1_1 : type_of% @_root_.Spec.Lexical.start_5 := by
  apply certify <;> decide +kernel

theorem start_6._proof_1_1 : type_of% @_root_.Spec.Lexical.start_6 := by
  apply certify <;> decide +kernel

theorem continue_0._proof_1_1 : type_of% @_root_.Spec.Lexical.continue_0 := by
  apply certify <;> decide +kernel

theorem continue_1._proof_1_1 : type_of% @_root_.Spec.Lexical.continue_1 := by
  apply certify <;> decide +kernel

theorem continue_2._proof_1_1 : type_of% @_root_.Spec.Lexical.continue_2 := by
  apply certify <;> decide +kernel

theorem continue_3._proof_1_1 : type_of% @_root_.Spec.Lexical.continue_3 := by
  apply certify <;> decide +kernel

theorem continue_4._proof_1_1 : type_of% @_root_.Spec.Lexical.continue_4 := by
  apply certify <;> decide +kernel

theorem continue_5._proof_1_1 : type_of% @_root_.Spec.Lexical.continue_5 := by
  apply certify <;> decide +kernel

theorem continue_6._proof_1_1 : type_of% @_root_.Spec.Lexical.continue_6 := by
  apply certify <;> decide +kernel

theorem continue_7._proof_1_1 : type_of% @_root_.Spec.Lexical.continue_7 := by
  apply certify <;> decide +kernel

theorem start_sub_continue._proof_1_1 : type_of% @_root_.Spec.Lexical.start_sub_continue := by
  simp only [xid_start_ranges, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · apply adjacent (table_ranges XID_CONTINUE_0) (table_ranges XID_CONTINUE_1)
    · decide +kernel
    · intro s hs
      simp only [xid_continue_ranges, List.mem_append] at hs ⊢
      tauto
  · apply adjacent (table_ranges XID_CONTINUE_1) (table_ranges XID_CONTINUE_2)
    · decide +kernel
    · intro s hs
      simp only [xid_continue_ranges, List.mem_append] at hs ⊢
      tauto
  · apply adjacent (table_ranges XID_CONTINUE_2) (table_ranges XID_CONTINUE_3)
    · decide +kernel
    · intro s hs
      simp only [xid_continue_ranges, List.mem_append] at hs ⊢
      tauto
  · apply adjacent (table_ranges XID_CONTINUE_3) (table_ranges XID_CONTINUE_4)
    · decide +kernel
    · intro s hs
      simp only [xid_continue_ranges, List.mem_append] at hs ⊢
      tauto
  · apply adjacent (table_ranges XID_CONTINUE_4) (table_ranges XID_CONTINUE_5)
    · decide +kernel
    · intro s hs
      simp only [xid_continue_ranges, List.mem_append] at hs ⊢
      tauto
  · apply adjacent (table_ranges XID_CONTINUE_5) (table_ranges XID_CONTINUE_6)
    · decide +kernel
    · intro s hs
      simp only [xid_continue_ranges, List.mem_append] at hs ⊢
      tauto
  · apply adjacent (table_ranges XID_CONTINUE_6) (table_ranges XID_CONTINUE_7)
    · decide +kernel
    · intro s hs
      simp only [xid_continue_ranges, List.mem_append] at hs ⊢
      tauto

end TrOv.Spec.Lexical
