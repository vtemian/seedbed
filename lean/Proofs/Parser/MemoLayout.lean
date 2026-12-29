import Aeneas
import SeedbedPython.Funs
open Aeneas Aeneas.Std

namespace seedbed_python.parser

def MemoRow.link (row : MemoRow) : Nat :=
  if row.primary.val < 2147483648 then 0 else row.saved.val + 1

theorem link_zero_iff (row : MemoRow) : row.link = 0 ↔ row.primary.val < 2147483648 := by
  unfold MemoRow.link
  split <;> simp_all

structure MemoTable.Valid (m : MemoTable) : Prop where
  size : m.rows.val.length ≤ U32.max
  count : m.extra.val.length = m.rows.val.countP (fun row => row.link != 0)
  bounds (i : Nat) (hi : i < m.rows.val.length) : m.rows.val[i].link ≤ m.extra.val.length
  unique (i j : Nat) (hi : i < m.rows.val.length) (hj : j < m.rows.val.length)
    (hn : m.rows.val[i].link ≠ 0) (he : m.rows.val[i].link = m.rows.val[j].link) : i = j

namespace MemoTable.Valid

theorem init (m : MemoTable) (hl : m.rows.val.length ≤ U32.max)
    (hz : ∀ i (hi : i < m.rows.val.length), m.rows.val[i].link = 0)
    (he : m.extra.val = []) : m.Valid := by
  refine ⟨hl, ?_, ?_, ?_⟩
  · rw [he, List.length_nil]
    apply Eq.symm
    apply List.countP_eq_zero.mpr
    intro row hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    simp [hz i hi]
  · intro i hi
    exact (hz i hi).trans_le (Nat.zero_le _)
  · intro i j hi hj hn
    exact (hn (hz i hi)).elim

variable {m : MemoTable}

theorem set_row (hv : m.Valid) (i : Nat) (hi : i < m.rows.val.length)
    (row : MemoRow) (rows : alloc.vec.Vec MemoRow) (hr : rows.val = m.rows.val.set i row)
    (he : row.link = m.rows.val[i].link) : Valid ⟨rows, m.extra⟩ := by
  have hl : rows.val.length = m.rows.val.length := by simp [hr]
  have same (j : Nat) (hj : j < rows.val.length) :
      rows.val[j].link = (m.rows.val[j]'(hl ▸ hj)).link := by
    simp only [hr, List.getElem_set]
    split
    · rename_i h
      subst j
      exact he
    · rfl
  refine ⟨hl.trans_le hv.size, ?_, ?_, ?_⟩
  · simp only [hr, List.countP_set hi, he, ← hv.count]
    by_cases hn : m.rows.val[i].link = 0
    · simp [hn]
    · have hpos := Nat.le_trans (Nat.pos_of_ne_zero hn) (hv.bounds i hi)
      simp [hn, Nat.sub_add_cancel hpos]
  · intro j hj
    exact (same j hj).trans_le (hv.bounds j _)
  · intro j k hj hk hn heq
    exact hv.unique j k _ _ (by rwa [← same j hj]) ((same j hj).symm.trans (heq.trans (same k hk)))

theorem set_extra (hv : m.Valid) (extra : alloc.vec.Vec ExtraRow)
    (he : extra.val.length = m.extra.val.length) : Valid ⟨m.rows, extra⟩ :=
  ⟨hv.size, he.trans hv.count, fun i hi => (hv.bounds i hi).trans_eq he.symm, hv.unique⟩

theorem room (hv : m.Valid) (i : Nat) (hi : i < m.rows.val.length)
    (hz : m.rows.val[i].link = 0) : m.extra.val.length + 1 ≤ U32.max := by
  apply Nat.le_trans _ hv.size
  rw [hv.count]
  apply Nat.lt_of_le_of_ne List.countP_le_length
  intro h
  have hused := List.countP_eq_length.mp h _ (List.getElem_mem hi)
  simp [hz] at hused

theorem push (hv : m.Valid) (i : Nat) (hi : i < m.rows.val.length)
    (hz : m.rows.val[i].link = 0) (row : MemoRow) (rows : alloc.vec.Vec MemoRow)
    (extra : alloc.vec.Vec ExtraRow) (hr : rows.val = m.rows.val.set i row)
    (he : row.link = m.extra.val.length + 1)
    (hl : extra.val.length = m.extra.val.length + 1) : Valid ⟨rows, extra⟩ := by
  have hlen : rows.val.length = m.rows.val.length := by simp [hr]
  refine ⟨hlen.trans_le hv.size, ?_, ?_, ?_⟩
  · simp [hl, hr, List.countP_set hi, he, hz, ← hv.count]
  · intro j hj
    simp only [hl, hr, List.getElem_set]
    split
    · exact he.le
    · exact Nat.le_succ_of_le (hv.bounds j _)
  · intro j k hj hk hn heq
    have hj' : j < m.rows.val.length := hlen ▸ hj
    have hk' : k < m.rows.val.length := hlen ▸ hk
    simp only [hr, List.getElem_set] at hn heq
    by_cases hij : i = j
    · by_cases hik : i = k
      · exact hij.symm.trans hik
      · rw [ite_eq_left hij, ite_eq_right hik, he] at heq
        exact (Nat.not_succ_le_self _ (heq.trans_le (hv.bounds k hk'))).elim
    · rw [ite_eq_right hij] at hn heq
      by_cases hik : i = k
      · rw [ite_eq_left hik, he] at heq
        exact (Nat.not_succ_le_self _ (heq.symm.trans_le (hv.bounds j hj'))).elim
      · rw [ite_eq_right hik] at heq
        exact hv.unique j k hj' hk' hn heq

end MemoTable.Valid

end seedbed_python.parser
