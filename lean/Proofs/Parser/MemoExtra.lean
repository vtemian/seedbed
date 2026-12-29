import Proofs.Parser.MemoLayout
import Proofs.Parser.MemoRow
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

private theorem extraAt_push (l : List ExtraRow) (n : Nat) (hn : n ≤ l.length) :
    extraAt (l ++ [emptyExtra]) n = extraAt l n := by
  unfold extraAt
  split
  · rfl
  · rw [List.getElem?_append_left (by scalar_tac : n - 1 < l.length)]

private theorem allocate_empty (m : MemoTable) (hv : m.Valid) (i : Nat)
    (hi : i < m.rows.val.length) (hz : m.rows.val[i].extra.val = 0)
    (next : U32) (hn : next.val = m.extra.val.length + 1) :
    (m.rows.val.set i { m.rows.val[i] with extra := next }).mapIdx
      (logicalRow (m.extra.val ++ [emptyExtra])) = m.val := by
  unfold MemoTable.val
  apply List.ext_getElem (by simp)
  intro j hj hj'
  simp only [List.getElem_mapIdx, List.getElem_set]
  funext rule
  split
  · rename_i h
    subst j
    simp [logicalRow, extraAt, hz, hn]
  · have hlt : j < m.rows.val.length := by simpa using hj'
    simp only [logicalRow, extraAt_push _ _ (hv.bounds j hlt)]

theorem extra_index_spec (m : MemoTable) (pos : Usize) (hv : m.Valid)
    (hp : pos.val < m.rows.val.length) :
    extra_index m pos ⦃ o m' => m'.Valid ∧ m'.val = m.val ∧
      ∃ (j : Usize) (h : pos.val < m'.rows.val.length),
        o = some j ∧ j.val < m'.extra.val.length ∧ m'.rows.val[pos.val].extra.val = j.val + 1 ⦄ := by
  unfold extra_index
  step as ⟨mr, hmr⟩
  subst hmr
  split
  · rename_i hn
    have hb := hv.bounds pos.val hp
    step with widen_exact as ⟨i, hi⟩
    step as ⟨j, hj⟩
    exact ⟨hv, j, hp, rfl, by scalar_tac, by scalar_tac⟩
  · rename_i he
    have hz : m.rows.val[pos.val].extra.val = 0 := by scalar_tac
    have hroom := hv.room pos.val hp hz
    have hlt : m.extra.val.length < Usize.max := by scalar_tac
    step as ⟨index, hindex⟩
    step as ⟨r, hr, hbig⟩
    obtain ⟨next, rfl, hn⟩ := hr (by scalar_tac)
    have hnext : next.val = m.extra.val.length + 1 := by scalar_tac
    step as ⟨extra, hextra⟩
    step as ⟨row, back, hrow, hback⟩
    subst hrow hback
    have hlen : extra.val.length = m.extra.val.length + 1 := by simp [hextra]
    refine ⟨hv.push pos.val hp hz _ _ extra (alloc.vec.Vec.set_val_eq _ _ _) hnext hlen, ?_,
      m.extra.len, by simpa using hp, rfl, ?_, ?_⟩
    · simp only [MemoTable.val, alloc.vec.Vec.set_val_eq, hextra]
      exact allocate_empty m hv pos.val hp hz next hnext
    · scalar_tac
    · simp only [alloc.vec.Vec.set_val_eq, List.getElem_set_self]
      exact hnext

end seedbed_python.parser
