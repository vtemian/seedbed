import Proofs.Parser.MemoDirect
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem memo_get_exact (s : Parser) (pos : Usize) (rule : Memoized) :
    memo_get s pos rule ⦃ m => (∀ h : pos.val < s.memo.val.length, m = memoAt s.memo.val[pos.val] rule) ∧
      (s.memo.val.length ≤ pos.val → m = .Unknown) ⦄ := by
  unfold memo_get
  dsimp only
  split
  · simp only [WP.spec_ok, MemoTable.val, List.length_mapIdx]
    exact ⟨fun h => by scalar_tac, fun _ => trivial⟩
  have hp : pos.val < s.memo.rows.val.length := by scalar_tac
  simp only [MemoTable.val, List.length_mapIdx, List.getElem_mapIdx, Nat.not_le.mpr hp,
    IsEmpty.forall_iff, and_true]
  step as ⟨row, hrow⟩
  step with memo_index_spec rule as ⟨index, hi⟩
  subst row
  have hs := spill_val
  split
  · have hz : s.memo.rows.val[pos.val].link = 0 := (link_zero_iff _).mpr (by scalar_tac)
    have ht := tag_val
    simp only [memoAt, logicalRow, hz, ↓reduceIte, inlineRow, ← hi]
    split
    · step with decode_direct_spec as ⟨v, hv⟩
      rw [ite_eq_left (by scalar_tac)]
      exact hv
    · split
      · step as ⟨code, hc⟩
        step with decode_direct_spec as ⟨v, hv⟩
        rw [hv, hc, ht]
        split_ifs <;> first | rfl | scalar_tac
      · simp only [WP.spec_ok]
        intro _
        split_ifs <;> first | rfl | scalar_tac
    · split
      · step as ⟨code, hc⟩
        step with decode_direct_spec as ⟨v, hv⟩
        rw [hv, hc, ht]
        split_ifs <;> first | rfl | scalar_tac
      · simp only [WP.spec_ok]
        intro _
        split_ifs <;> first | rfl | scalar_tac
    · simp only [WP.spec_ok]
      intro _
      rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac),
        ite_eq_right (by scalar_tac)]
  have hn : s.memo.rows.val[pos.val].link = s.memo.rows.val[pos.val].saved.val + 1 := by
    unfold MemoRow.link
    rw [ite_eq_right (by scalar_tac)]
  have hb := memo_index_lt rule
  step with widen_exact as ⟨extra, he⟩
  simp only [memoAt, logicalRow, hn, ← he, Nat.succ_ne_zero, ↓reduceIte, extraAt, Nat.add_sub_cancel]
  split
  · have h : s.memo.extra.val.length ≤ extra.val := by scalar_tac
    simp only [WP.spec_ok, List.getElem?_eq_none h, Option.getD_none, wideRow_empty, implies_true]
  have h : extra.val < s.memo.extra.val.length := by scalar_tac
  step as ⟨er, her⟩
  step as ⟨slot, hslot⟩
  step with decode_memo_spec as ⟨v, hv⟩
  simp only [hv, hslot, her, hi, List.getElem?_eq_getElem h, Option.getD_some, wideRow]

end seedbed_python.parser
