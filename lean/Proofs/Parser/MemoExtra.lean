import Proofs.Parser.MemoDirect
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem wideRow_set (wide : ExtraRow) (index : Usize) (slot : MemoSlot) (rule : Memoized) :
    wideRow ⟨wide.slots.set index slot⟩ rule =
      if index.val = rule.ctorIdx then decodeSlot slot else wideRow wide rule := by
  simp only [wideRow, Array.set_val_eq, List.getElem_set]
  split <;> rfl

theorem promote_spec (pos : Usize) (row : MemoRow) :
    promote pos row ⦃ wide => wideRow wide = inlineRow pos.val row ⦄ := by
  unfold promote
  step with decode_direct_spec pos row.primary as ⟨p, hp⟩
  step with encode_memo_spec p as ⟨primary, hprimary⟩
  step as ⟨a, ha⟩
  step with decode_direct_spec pos row.saved as ⟨s, hs⟩
  step with encode_memo_spec s as ⟨saved, hsaved⟩
  step as ⟨b, hb⟩
  subst ha hb
  funext rule
  change wideRow ⟨(emptyExtra.slots.set 0#usize primary).set 1#usize saved⟩ rule = _
  rw [wideRow_set ⟨emptyExtra.slots.set 0#usize primary⟩ 1#usize saved,
    wideRow_set emptyExtra 0#usize primary, wideRow_empty, hprimary, hsaved, hp, hs,
    stored_direct, stored_direct]
  simp only [inlineRow, show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl]
  split_ifs <;> first | rfl | scalar_tac

private theorem extraAt_push (l : List ExtraRow) (wide : ExtraRow) (n : Nat) (hn : n ≤ l.length) :
    extraAt (l ++ [wide]) n = extraAt l n := by
  unfold extraAt
  split
  · rfl
  · rw [List.getElem?_append_left (by scalar_tac : n - 1 < l.length)]

private theorem allocate_wide (m : MemoTable) (hv : m.Valid) (i : Nat)
    (hi : i < m.rows.val.length) (hz : m.rows.val[i].link = 0)
    (next : MemoRow) (hn : next.link = m.extra.val.length + 1)
    (wide : ExtraRow) (hw : wideRow wide = inlineRow i m.rows.val[i]) :
    (m.rows.val.set i next).mapIdx (logicalRow (m.extra.val ++ [wide])) = m.val := by
  unfold MemoTable.val
  apply List.ext_getElem (by simp)
  intro j hj hj'
  simp only [List.getElem_mapIdx, List.getElem_set]
  split
  · rename_i h
    subst j
    simp [logicalRow, extraAt, hz, hn, hw]
  · have hlt : j < m.rows.val.length := by simpa using hj'
    simp only [logicalRow, extraAt_push _ wide _ (hv.bounds j hlt)]

theorem extra_index_spec (m : MemoTable) (pos : Usize) (hv : m.Valid)
    (hp : pos.val < m.rows.val.length) :
    extra_index m pos ⦃ o m' => m'.Valid ∧ m'.val = m.val ∧
      ∃ (j : Usize) (h : pos.val < m'.rows.val.length),
        o = some j ∧ j.val < m'.extra.val.length ∧ m'.rows.val[pos.val].link = j.val + 1 ⦄ := by
  unfold extra_index
  step as ⟨mr, hmr⟩
  subst hmr
  have hs := spill_val
  split
  · have hn : m.rows.val[pos.val].link = m.rows.val[pos.val].saved.val + 1 := by
      unfold MemoRow.link
      rw [ite_eq_right (by scalar_tac)]
    have hb := hv.bounds pos.val hp
    rw [hn] at hb
    step with widen_exact as ⟨i, hi⟩
    exact ⟨hv, i, hp, rfl, by scalar_tac, by rw [hn, hi]⟩
  · have hz : m.rows.val[pos.val].link = 0 := (link_zero_iff _).mpr (by scalar_tac)
    have hroom := hv.room pos.val hp hz
    have hlt : m.extra.val.length < Usize.max := by scalar_tac
    step as ⟨r, hr, hbig⟩
    obtain ⟨pointer, rfl, hn⟩ := hr (by scalar_tac)
    have hnext : (MemoRow.mk SPILL pointer).link = m.extra.val.length + 1 := by
      simp only [MemoRow.link, hs, Nat.lt_irrefl, ↓reduceIte]
      scalar_tac
    step with promote_spec pos m.rows.val[pos.val] as ⟨wide, hw⟩
    step as ⟨extra, hextra⟩
    step as ⟨row, back, hrow, hback⟩
    subst hrow hback
    have hlen : extra.val.length = m.extra.val.length + 1 := by simp [hextra]
    refine ⟨hv.push pos.val hp hz ⟨SPILL, pointer⟩ _ extra (alloc.vec.Vec.set_val_eq _ _ _) hnext hlen, ?_,
      m.extra.len, by simpa using hp, rfl, ?_, ?_⟩
    · simp only [MemoTable.val, alloc.vec.Vec.set_val_eq, hextra]
      exact allocate_wide m hv pos.val hp hz _ hnext wide hw
    · scalar_tac
    · simp only [alloc.vec.Vec.set_val_eq, List.getElem_set_self]
      exact hnext

end seedbed_python.parser
