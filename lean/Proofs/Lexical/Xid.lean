import Aeneas
import SeedbedPython.Funs
import Proofs.Name
import Spec.Lexical.Names
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical

open Spec Spec.Lexical

def fits (lo hi : Nat) (l : List (Nat × Nat)) : Bool :=
  l.all fun r => lo ≤ r.1 && r.1 ≤ r.2 && r.2 < hi

def hits (c : Nat) (l : List (Nat × Nat)) : Bool := l.any fun r => r.1 ≤ c && c ≤ r.2

end Proofs.Lexical

namespace Spec.Lexical

open Proofs.Lexical

theorem hits_append (c : Nat) (l m : List (Nat × Nat)) : hits c (l ++ m) = (hits c l || hits c m) :=
  List.any_append

theorem hits_of_fits (lo hi c : Nat) (l : List (Nat × Nat)) (h : fits lo hi l = true)
    (hc : c < lo ∨ hi ≤ c) : hits c l = false := by
  simp only [fits, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [hits, List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, not_and]
  intro r hr h1 h2
  have := h r hr
  scalar_tac

theorem start_0 : fits 0x0 0xB83 (table_ranges seedbed_python.lexer.xid.XID_START_0) = true ∧
    (table_ranges seedbed_python.lexer.xid.XID_START_0).Pairwise (fun r s => r.2 < s.1) := by
  decide +kernel

theorem start_1 : fits 0xB83 0x1760 (table_ranges seedbed_python.lexer.xid.XID_START_1) = true ∧
    (table_ranges seedbed_python.lexer.xid.XID_START_1).Pairwise (fun r s => r.2 < s.1) := by
  decide +kernel

theorem start_2 : fits 0x1760 0xA500 (table_ranges seedbed_python.lexer.xid.XID_START_2) = true ∧
    (table_ranges seedbed_python.lexer.xid.XID_START_2).Pairwise (fun r s => r.2 < s.1) := by
  decide +kernel

theorem start_3 : fits 0xA500 0x103A0 (table_ranges seedbed_python.lexer.xid.XID_START_3) = true ∧
    (table_ranges seedbed_python.lexer.xid.XID_START_3).Pairwise (fun r s => r.2 < s.1) := by
  decide +kernel

theorem start_4 : fits 0x103A0 0x113B7 (table_ranges seedbed_python.lexer.xid.XID_START_4) = true ∧
    (table_ranges seedbed_python.lexer.xid.XID_START_4).Pairwise (fun r s => r.2 < s.1) := by
  decide +kernel

theorem start_5 : fits 0x113B7 0x1D4A9 (table_ranges seedbed_python.lexer.xid.XID_START_5) = true ∧
    (table_ranges seedbed_python.lexer.xid.XID_START_5).Pairwise (fun r s => r.2 < s.1) := by
  decide +kernel

theorem start_6 : fits 0x1D4A9 0x100000000 (table_ranges seedbed_python.lexer.xid.XID_START_6) = true ∧
    (table_ranges seedbed_python.lexer.xid.XID_START_6).Pairwise (fun r s => r.2 < s.1) := by
  decide +kernel

theorem xid_start_chunk_0 (c : Nat) (h1 : 0x0 ≤ c) (h2 : c < 0xB83) :
    xid_start c = hits c (table_ranges seedbed_python.lexer.xid.XID_START_0) := by
  show hits c xid_start_ranges = _
  simp only [xid_start_ranges, hits_append]
  rw [hits_of_fits 0xB83 0x1760 c _ start_1.1 (by scalar_tac),
    hits_of_fits 0x1760 0xA500 c _ start_2.1 (by scalar_tac),
    hits_of_fits 0xA500 0x103A0 c _ start_3.1 (by scalar_tac),
    hits_of_fits 0x103A0 0x113B7 c _ start_4.1 (by scalar_tac),
    hits_of_fits 0x113B7 0x1D4A9 c _ start_5.1 (by scalar_tac),
    hits_of_fits 0x1D4A9 0x100000000 c _ start_6.1 (by scalar_tac)]
  simp only [Bool.or_false]

theorem xid_start_chunk_1 (c : Nat) (h1 : 0xB83 ≤ c) (h2 : c < 0x1760) :
    xid_start c = hits c (table_ranges seedbed_python.lexer.xid.XID_START_1) := by
  show hits c xid_start_ranges = _
  simp only [xid_start_ranges, hits_append]
  rw [hits_of_fits 0x0 0xB83 c _ start_0.1 (by scalar_tac),
    hits_of_fits 0x1760 0xA500 c _ start_2.1 (by scalar_tac),
    hits_of_fits 0xA500 0x103A0 c _ start_3.1 (by scalar_tac),
    hits_of_fits 0x103A0 0x113B7 c _ start_4.1 (by scalar_tac),
    hits_of_fits 0x113B7 0x1D4A9 c _ start_5.1 (by scalar_tac),
    hits_of_fits 0x1D4A9 0x100000000 c _ start_6.1 (by scalar_tac)]
  simp only [Bool.false_or, Bool.or_false]

theorem xid_start_chunk_2 (c : Nat) (h1 : 0x1760 ≤ c) (h2 : c < 0xA500) :
    xid_start c = hits c (table_ranges seedbed_python.lexer.xid.XID_START_2) := by
  show hits c xid_start_ranges = _
  simp only [xid_start_ranges, hits_append]
  rw [hits_of_fits 0x0 0xB83 c _ start_0.1 (by scalar_tac),
    hits_of_fits 0xB83 0x1760 c _ start_1.1 (by scalar_tac),
    hits_of_fits 0xA500 0x103A0 c _ start_3.1 (by scalar_tac),
    hits_of_fits 0x103A0 0x113B7 c _ start_4.1 (by scalar_tac),
    hits_of_fits 0x113B7 0x1D4A9 c _ start_5.1 (by scalar_tac),
    hits_of_fits 0x1D4A9 0x100000000 c _ start_6.1 (by scalar_tac)]
  simp only [Bool.false_or, Bool.or_false]

theorem xid_start_chunk_3 (c : Nat) (h1 : 0xA500 ≤ c) (h2 : c < 0x103A0) :
    xid_start c = hits c (table_ranges seedbed_python.lexer.xid.XID_START_3) := by
  show hits c xid_start_ranges = _
  simp only [xid_start_ranges, hits_append]
  rw [hits_of_fits 0x0 0xB83 c _ start_0.1 (by scalar_tac),
    hits_of_fits 0xB83 0x1760 c _ start_1.1 (by scalar_tac),
    hits_of_fits 0x1760 0xA500 c _ start_2.1 (by scalar_tac),
    hits_of_fits 0x103A0 0x113B7 c _ start_4.1 (by scalar_tac),
    hits_of_fits 0x113B7 0x1D4A9 c _ start_5.1 (by scalar_tac),
    hits_of_fits 0x1D4A9 0x100000000 c _ start_6.1 (by scalar_tac)]
  simp only [Bool.false_or, Bool.or_false]

theorem xid_start_chunk_4 (c : Nat) (h1 : 0x103A0 ≤ c) (h2 : c < 0x113B7) :
    xid_start c = hits c (table_ranges seedbed_python.lexer.xid.XID_START_4) := by
  show hits c xid_start_ranges = _
  simp only [xid_start_ranges, hits_append]
  rw [hits_of_fits 0x0 0xB83 c _ start_0.1 (by scalar_tac),
    hits_of_fits 0xB83 0x1760 c _ start_1.1 (by scalar_tac),
    hits_of_fits 0x1760 0xA500 c _ start_2.1 (by scalar_tac),
    hits_of_fits 0xA500 0x103A0 c _ start_3.1 (by scalar_tac),
    hits_of_fits 0x113B7 0x1D4A9 c _ start_5.1 (by scalar_tac),
    hits_of_fits 0x1D4A9 0x100000000 c _ start_6.1 (by scalar_tac)]
  simp only [Bool.false_or, Bool.or_false]

theorem xid_start_chunk_5 (c : Nat) (h1 : 0x113B7 ≤ c) (h2 : c < 0x1D4A9) :
    xid_start c = hits c (table_ranges seedbed_python.lexer.xid.XID_START_5) := by
  show hits c xid_start_ranges = _
  simp only [xid_start_ranges, hits_append]
  rw [hits_of_fits 0x0 0xB83 c _ start_0.1 (by scalar_tac),
    hits_of_fits 0xB83 0x1760 c _ start_1.1 (by scalar_tac),
    hits_of_fits 0x1760 0xA500 c _ start_2.1 (by scalar_tac),
    hits_of_fits 0xA500 0x103A0 c _ start_3.1 (by scalar_tac),
    hits_of_fits 0x103A0 0x113B7 c _ start_4.1 (by scalar_tac),
    hits_of_fits 0x1D4A9 0x100000000 c _ start_6.1 (by scalar_tac)]
  simp only [Bool.false_or, Bool.or_false]

theorem xid_start_chunk_6 (c : Nat) (h1 : 0x1D4A9 ≤ c) (h2 : c < 0x100000000) :
    xid_start c = hits c (table_ranges seedbed_python.lexer.xid.XID_START_6) := by
  show hits c xid_start_ranges = _
  simp only [xid_start_ranges, hits_append]
  rw [hits_of_fits 0x0 0xB83 c _ start_0.1 (by scalar_tac),
    hits_of_fits 0xB83 0x1760 c _ start_1.1 (by scalar_tac),
    hits_of_fits 0x1760 0xA500 c _ start_2.1 (by scalar_tac),
    hits_of_fits 0xA500 0x103A0 c _ start_3.1 (by scalar_tac),
    hits_of_fits 0x103A0 0x113B7 c _ start_4.1 (by scalar_tac),
    hits_of_fits 0x113B7 0x1D4A9 c _ start_5.1 (by scalar_tac)]
  simp only [Bool.false_or, Bool.or_false]

theorem continue_0 : fits 0x0 0xAE6 (table_ranges seedbed_python.lexer.xid.XID_CONTINUE_0) = true ∧
    (table_ranges seedbed_python.lexer.xid.XID_CONTINUE_0).Pairwise (fun r s => r.2 < s.1) := by
  decide +kernel

theorem continue_1 : fits 0xAE6 0xF3E (table_ranges seedbed_python.lexer.xid.XID_CONTINUE_1) = true ∧
    (table_ranges seedbed_python.lexer.xid.XID_CONTINUE_1).Pairwise (fun r s => r.2 < s.1) := by
  decide +kernel

theorem continue_2 : fits 0xF3E 0x200C (table_ranges seedbed_python.lexer.xid.XID_CONTINUE_2) = true ∧
    (table_ranges seedbed_python.lexer.xid.XID_CONTINUE_2).Pairwise (fun r s => r.2 < s.1) := by
  decide +kernel

theorem continue_3 : fits 0x200C 0xFA70 (table_ranges seedbed_python.lexer.xid.XID_CONTINUE_3) = true ∧
    (table_ranges seedbed_python.lexer.xid.XID_CONTINUE_3).Pairwise (fun r s => r.2 < s.1) := by
  decide +kernel

theorem continue_4 : fits 0xFA70 0x10B00 (table_ranges seedbed_python.lexer.xid.XID_CONTINUE_4) = true ∧
    (table_ranges seedbed_python.lexer.xid.XID_CONTINUE_4).Pairwise (fun r s => r.2 < s.1) := by
  decide +kernel

theorem continue_5 : fits 0x10B00 0x11950 (table_ranges seedbed_python.lexer.xid.XID_CONTINUE_5) = true ∧
    (table_ranges seedbed_python.lexer.xid.XID_CONTINUE_5).Pairwise (fun r s => r.2 < s.1) := by
  decide +kernel

theorem continue_6 : fits 0x11950 0x1D4AE (table_ranges seedbed_python.lexer.xid.XID_CONTINUE_6) = true ∧
    (table_ranges seedbed_python.lexer.xid.XID_CONTINUE_6).Pairwise (fun r s => r.2 < s.1) := by
  decide +kernel

theorem continue_7 : fits 0x1D4AE 0x100000000 (table_ranges seedbed_python.lexer.xid.XID_CONTINUE_7) = true ∧
    (table_ranges seedbed_python.lexer.xid.XID_CONTINUE_7).Pairwise (fun r s => r.2 < s.1) := by
  decide +kernel

theorem xid_continue_chunk_0 (c : Nat) (h1 : 0x0 ≤ c) (h2 : c < 0xAE6) :
    xid_continue c = hits c (table_ranges seedbed_python.lexer.xid.XID_CONTINUE_0) := by
  show hits c xid_continue_ranges = _
  simp only [xid_continue_ranges, hits_append]
  rw [hits_of_fits 0xAE6 0xF3E c _ continue_1.1 (by scalar_tac),
    hits_of_fits 0xF3E 0x200C c _ continue_2.1 (by scalar_tac),
    hits_of_fits 0x200C 0xFA70 c _ continue_3.1 (by scalar_tac),
    hits_of_fits 0xFA70 0x10B00 c _ continue_4.1 (by scalar_tac),
    hits_of_fits 0x10B00 0x11950 c _ continue_5.1 (by scalar_tac),
    hits_of_fits 0x11950 0x1D4AE c _ continue_6.1 (by scalar_tac),
    hits_of_fits 0x1D4AE 0x100000000 c _ continue_7.1 (by scalar_tac)]
  simp only [Bool.or_false]

theorem xid_continue_chunk_1 (c : Nat) (h1 : 0xAE6 ≤ c) (h2 : c < 0xF3E) :
    xid_continue c = hits c (table_ranges seedbed_python.lexer.xid.XID_CONTINUE_1) := by
  show hits c xid_continue_ranges = _
  simp only [xid_continue_ranges, hits_append]
  rw [hits_of_fits 0x0 0xAE6 c _ continue_0.1 (by scalar_tac),
    hits_of_fits 0xF3E 0x200C c _ continue_2.1 (by scalar_tac),
    hits_of_fits 0x200C 0xFA70 c _ continue_3.1 (by scalar_tac),
    hits_of_fits 0xFA70 0x10B00 c _ continue_4.1 (by scalar_tac),
    hits_of_fits 0x10B00 0x11950 c _ continue_5.1 (by scalar_tac),
    hits_of_fits 0x11950 0x1D4AE c _ continue_6.1 (by scalar_tac),
    hits_of_fits 0x1D4AE 0x100000000 c _ continue_7.1 (by scalar_tac)]
  simp only [Bool.false_or, Bool.or_false]

theorem xid_continue_chunk_2 (c : Nat) (h1 : 0xF3E ≤ c) (h2 : c < 0x200C) :
    xid_continue c = hits c (table_ranges seedbed_python.lexer.xid.XID_CONTINUE_2) := by
  show hits c xid_continue_ranges = _
  simp only [xid_continue_ranges, hits_append]
  rw [hits_of_fits 0x0 0xAE6 c _ continue_0.1 (by scalar_tac),
    hits_of_fits 0xAE6 0xF3E c _ continue_1.1 (by scalar_tac),
    hits_of_fits 0x200C 0xFA70 c _ continue_3.1 (by scalar_tac),
    hits_of_fits 0xFA70 0x10B00 c _ continue_4.1 (by scalar_tac),
    hits_of_fits 0x10B00 0x11950 c _ continue_5.1 (by scalar_tac),
    hits_of_fits 0x11950 0x1D4AE c _ continue_6.1 (by scalar_tac),
    hits_of_fits 0x1D4AE 0x100000000 c _ continue_7.1 (by scalar_tac)]
  simp only [Bool.false_or, Bool.or_false]

theorem xid_continue_chunk_3 (c : Nat) (h1 : 0x200C ≤ c) (h2 : c < 0xFA70) :
    xid_continue c = hits c (table_ranges seedbed_python.lexer.xid.XID_CONTINUE_3) := by
  show hits c xid_continue_ranges = _
  simp only [xid_continue_ranges, hits_append]
  rw [hits_of_fits 0x0 0xAE6 c _ continue_0.1 (by scalar_tac),
    hits_of_fits 0xAE6 0xF3E c _ continue_1.1 (by scalar_tac),
    hits_of_fits 0xF3E 0x200C c _ continue_2.1 (by scalar_tac),
    hits_of_fits 0xFA70 0x10B00 c _ continue_4.1 (by scalar_tac),
    hits_of_fits 0x10B00 0x11950 c _ continue_5.1 (by scalar_tac),
    hits_of_fits 0x11950 0x1D4AE c _ continue_6.1 (by scalar_tac),
    hits_of_fits 0x1D4AE 0x100000000 c _ continue_7.1 (by scalar_tac)]
  simp only [Bool.false_or, Bool.or_false]

theorem xid_continue_chunk_4 (c : Nat) (h1 : 0xFA70 ≤ c) (h2 : c < 0x10B00) :
    xid_continue c = hits c (table_ranges seedbed_python.lexer.xid.XID_CONTINUE_4) := by
  show hits c xid_continue_ranges = _
  simp only [xid_continue_ranges, hits_append]
  rw [hits_of_fits 0x0 0xAE6 c _ continue_0.1 (by scalar_tac),
    hits_of_fits 0xAE6 0xF3E c _ continue_1.1 (by scalar_tac),
    hits_of_fits 0xF3E 0x200C c _ continue_2.1 (by scalar_tac),
    hits_of_fits 0x200C 0xFA70 c _ continue_3.1 (by scalar_tac),
    hits_of_fits 0x10B00 0x11950 c _ continue_5.1 (by scalar_tac),
    hits_of_fits 0x11950 0x1D4AE c _ continue_6.1 (by scalar_tac),
    hits_of_fits 0x1D4AE 0x100000000 c _ continue_7.1 (by scalar_tac)]
  simp only [Bool.false_or, Bool.or_false]

theorem xid_continue_chunk_5 (c : Nat) (h1 : 0x10B00 ≤ c) (h2 : c < 0x11950) :
    xid_continue c = hits c (table_ranges seedbed_python.lexer.xid.XID_CONTINUE_5) := by
  show hits c xid_continue_ranges = _
  simp only [xid_continue_ranges, hits_append]
  rw [hits_of_fits 0x0 0xAE6 c _ continue_0.1 (by scalar_tac),
    hits_of_fits 0xAE6 0xF3E c _ continue_1.1 (by scalar_tac),
    hits_of_fits 0xF3E 0x200C c _ continue_2.1 (by scalar_tac),
    hits_of_fits 0x200C 0xFA70 c _ continue_3.1 (by scalar_tac),
    hits_of_fits 0xFA70 0x10B00 c _ continue_4.1 (by scalar_tac),
    hits_of_fits 0x11950 0x1D4AE c _ continue_6.1 (by scalar_tac),
    hits_of_fits 0x1D4AE 0x100000000 c _ continue_7.1 (by scalar_tac)]
  simp only [Bool.false_or, Bool.or_false]

theorem xid_continue_chunk_6 (c : Nat) (h1 : 0x11950 ≤ c) (h2 : c < 0x1D4AE) :
    xid_continue c = hits c (table_ranges seedbed_python.lexer.xid.XID_CONTINUE_6) := by
  show hits c xid_continue_ranges = _
  simp only [xid_continue_ranges, hits_append]
  rw [hits_of_fits 0x0 0xAE6 c _ continue_0.1 (by scalar_tac),
    hits_of_fits 0xAE6 0xF3E c _ continue_1.1 (by scalar_tac),
    hits_of_fits 0xF3E 0x200C c _ continue_2.1 (by scalar_tac),
    hits_of_fits 0x200C 0xFA70 c _ continue_3.1 (by scalar_tac),
    hits_of_fits 0xFA70 0x10B00 c _ continue_4.1 (by scalar_tac),
    hits_of_fits 0x10B00 0x11950 c _ continue_5.1 (by scalar_tac),
    hits_of_fits 0x1D4AE 0x100000000 c _ continue_7.1 (by scalar_tac)]
  simp only [Bool.false_or, Bool.or_false]

theorem xid_continue_chunk_7 (c : Nat) (h1 : 0x1D4AE ≤ c) (h2 : c < 0x100000000) :
    xid_continue c = hits c (table_ranges seedbed_python.lexer.xid.XID_CONTINUE_7) := by
  show hits c xid_continue_ranges = _
  simp only [xid_continue_ranges, hits_append]
  rw [hits_of_fits 0x0 0xAE6 c _ continue_0.1 (by scalar_tac),
    hits_of_fits 0xAE6 0xF3E c _ continue_1.1 (by scalar_tac),
    hits_of_fits 0xF3E 0x200C c _ continue_2.1 (by scalar_tac),
    hits_of_fits 0x200C 0xFA70 c _ continue_3.1 (by scalar_tac),
    hits_of_fits 0xFA70 0x10B00 c _ continue_4.1 (by scalar_tac),
    hits_of_fits 0x10B00 0x11950 c _ continue_5.1 (by scalar_tac),
    hits_of_fits 0x11950 0x1D4AE c _ continue_6.1 (by scalar_tac)]
  simp only [Bool.false_or, Bool.or_false]

theorem start_sub_continue : xid_start_ranges.all (fun r => xid_continue_ranges.any
    (fun s => s.1 ≤ r.1 && r.2 ≤ s.2)) = true := by
  decide +kernel

theorem xid_continue_of_start (c : Nat) (h : xid_start c = true) : xid_continue c = true := by
  have hs := start_sub_continue
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  simp only [xid_start, xid_continue, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨r, hr, h1, h2⟩ := h
  obtain ⟨s, hs1, hs2, hs3⟩ := hs r hr
  exact ⟨s, hs1, Nat.le_trans hs2 h1, Nat.le_trans h2 hs3⟩

end Spec.Lexical

namespace seedbed_python.lexer.name

open Spec.Lexical (table_ranges)
open Proofs.Lexical (fits hits)

def nat_ranges (rs : List (U32 × U32)) : List (Nat × Nat) := rs.map fun r => (r.1.val, r.2.val)

def Table (l : List (Nat × Nat)) : Prop :=
  (∀ i (hi : i < l.length), l[i].1 ≤ l[i].2) ∧
  (∀ i j (hi : i < l.length) (hj : j < l.length), i < j → l[i].2 < l[j].1)

theorem table_of (lo hi : Nat) (l : List (Nat × Nat))
    (h : fits lo hi l = true ∧ l.Pairwise (fun r s => r.2 < s.1)) : Table l := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun i hi => ?_, fun i j hi hj hij => List.pairwise_iff_getElem.1 h2 i j hi hj hij⟩
  simp only [fits, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
  exact (h1 l[i] (List.getElem_mem hi)).1.2

theorem in_ranges_loop_eq (ranges : Slice (U32 × U32)) (code : U32) (low high : Usize)
    (ht : Table (nat_ranges ranges.val)) (h1 : low.val ≤ high.val) (h2 : high.val ≤ ranges.length)
    (hout : ∀ i (hi : i < (nat_ranges ranges.val).length), (i < low.val ∨ high.val ≤ i) →
      ¬ ((nat_ranges ranges.val)[i].1 ≤ code.val ∧ code.val ≤ (nat_ranges ranges.val)[i].2)) :
    in_ranges_loop ranges code low high ⦃ b => b = hits code.val (nat_ranges ranges.val) ⦄ := by
  have hlen : (nat_ranges ranges.val).length = ranges.length := by
    simp only [nat_ranges, List.length_map]
  unfold in_ranges_loop
  split
  · step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨middle, hm⟩
    step as ⟨a, z, hp⟩
    have hml : middle.val < (nat_ranges ranges.val).length := by scalar_tac
    have hpm : (nat_ranges ranges.val)[middle.val] = (a.val, z.val) := by
      simp only [nat_ranges, List.getElem_map, ← hp]
    split
    · apply in_ranges_loop_eq ranges code low middle ht (by scalar_tac) (by scalar_tac)
      intro j hj hjc
      rcases hjc with hjc | hjc
      · exact hout j hj (Or.inl hjc)
      · rcases Nat.lt_or_ge middle.val j with g | g
        · have e1 := ht.2 middle.val j hml hj g
          have e2 := ht.1 middle.val hml
          rw [hpm] at e1 e2
          simp only at e1 e2
          scalar_tac
        · have e : j = middle.val := by scalar_tac
          subst e
          rw [hpm]
          simp only
          scalar_tac
    · split
      · step as ⟨low1, hl1⟩
        apply in_ranges_loop_eq ranges code low1 high ht (by scalar_tac) h2
        intro j hj hjc
        rcases hjc with hjc | hjc
        · rcases Nat.lt_or_ge j middle.val with g | g
          · have e1 := ht.2 j middle.val hj hml g
            have e2 := ht.1 middle.val hml
            rw [hpm] at e1 e2
            simp only at e1 e2
            scalar_tac
          · have e : j = middle.val := by scalar_tac
            subst e
            rw [hpm]
            simp only
            scalar_tac
        · exact hout j hj (Or.inr hjc)
      · simp only [WP.spec_ok]
        symm
        simp only [hits, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨(a.val, z.val), ?_, by scalar_tac, by scalar_tac⟩
        rw [← hpm]
        exact List.getElem_mem hml
  · simp only [WP.spec_ok]
    symm
    simp only [hits, List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro r hr g1 g2
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hr
    exact hout j hj (by scalar_tac) ⟨g1, g2⟩
termination_by high.val - low.val
decreasing_by all_goals scalar_decr_tac

theorem in_ranges_eq (ranges : Slice (U32 × U32)) (code : U32) (ht : Table (nat_ranges ranges.val)) :
    in_ranges ranges code ⦃ b => b = hits code.val (nat_ranges ranges.val) ⦄ := by
  unfold in_ranges
  apply in_ranges_loop_eq ranges code 0#usize _ ht (by scalar_tac) (by simp)
  intro i hi hc
  rcases hc with hc | hc
  · simp at hc
  · simp only [nat_ranges, List.length_map] at hi
    simp only [Slice.len_val] at hc
    scalar_tac

theorem xid_start_eq (code : U32) :
    xid.xid_start code ⦃ s => Table (nat_ranges s.val) ∧
      hits code.val (nat_ranges s.val) = Spec.Lexical.xid_start code.val ⦄ := by
  unfold xid.xid_start
  repeat' split
  all_goals simp only [WP.spec_ok, Array.val_to_slice]
  · exact ⟨table_of _ _ _ Spec.Lexical.start_0,
      (Spec.Lexical.xid_start_chunk_0 code.val (by scalar_tac) (by scalar_tac)).symm⟩
  · exact ⟨table_of _ _ _ Spec.Lexical.start_1,
      (Spec.Lexical.xid_start_chunk_1 code.val (by scalar_tac) (by scalar_tac)).symm⟩
  · exact ⟨table_of _ _ _ Spec.Lexical.start_2,
      (Spec.Lexical.xid_start_chunk_2 code.val (by scalar_tac) (by scalar_tac)).symm⟩
  · exact ⟨table_of _ _ _ Spec.Lexical.start_3,
      (Spec.Lexical.xid_start_chunk_3 code.val (by scalar_tac) (by scalar_tac)).symm⟩
  · exact ⟨table_of _ _ _ Spec.Lexical.start_4,
      (Spec.Lexical.xid_start_chunk_4 code.val (by scalar_tac) (by scalar_tac)).symm⟩
  · exact ⟨table_of _ _ _ Spec.Lexical.start_5,
      (Spec.Lexical.xid_start_chunk_5 code.val (by scalar_tac) (by scalar_tac)).symm⟩
  · exact ⟨table_of _ _ _ Spec.Lexical.start_6,
      (Spec.Lexical.xid_start_chunk_6 code.val (by scalar_tac) (by scalar_tac)).symm⟩

theorem xid_continue_eq (code : U32) :
    xid.xid_continue code ⦃ s => Table (nat_ranges s.val) ∧
      hits code.val (nat_ranges s.val) = Spec.Lexical.xid_continue code.val ⦄ := by
  unfold xid.xid_continue
  repeat' split
  all_goals simp only [WP.spec_ok, Array.val_to_slice]
  · exact ⟨table_of _ _ _ Spec.Lexical.continue_0,
      (Spec.Lexical.xid_continue_chunk_0 code.val (by scalar_tac) (by scalar_tac)).symm⟩
  · exact ⟨table_of _ _ _ Spec.Lexical.continue_1,
      (Spec.Lexical.xid_continue_chunk_1 code.val (by scalar_tac) (by scalar_tac)).symm⟩
  · exact ⟨table_of _ _ _ Spec.Lexical.continue_2,
      (Spec.Lexical.xid_continue_chunk_2 code.val (by scalar_tac) (by scalar_tac)).symm⟩
  · exact ⟨table_of _ _ _ Spec.Lexical.continue_3,
      (Spec.Lexical.xid_continue_chunk_3 code.val (by scalar_tac) (by scalar_tac)).symm⟩
  · exact ⟨table_of _ _ _ Spec.Lexical.continue_4,
      (Spec.Lexical.xid_continue_chunk_4 code.val (by scalar_tac) (by scalar_tac)).symm⟩
  · exact ⟨table_of _ _ _ Spec.Lexical.continue_5,
      (Spec.Lexical.xid_continue_chunk_5 code.val (by scalar_tac) (by scalar_tac)).symm⟩
  · exact ⟨table_of _ _ _ Spec.Lexical.continue_6,
      (Spec.Lexical.xid_continue_chunk_6 code.val (by scalar_tac) (by scalar_tac)).symm⟩
  · exact ⟨table_of _ _ _ Spec.Lexical.continue_7,
      (Spec.Lexical.xid_continue_chunk_7 code.val (by scalar_tac) (by scalar_tac)).symm⟩

end seedbed_python.lexer.name
