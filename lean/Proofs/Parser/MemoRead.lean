import Proofs.Parser.MemoRow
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
  split
  · have hh : rule.ctorIdx < 2 := by scalar_tac
    step as ⟨slot, hs⟩
    step with decode_memo_spec as ⟨v, hv⟩
    simp only [hv, hs, hi, memoAt, dite_eq_left hh, logicalRow]
  have hh : ¬ rule.ctorIdx < 2 := by scalar_tac
  have hb := memo_index_lt rule
  step with widen_exact as ⟨extra, he⟩
  simp only [memoAt, dite_eq_right hh, logicalRow, extraAt, ← he]
  split
  · rename_i hz
    simp only [WP.spec_ok, hz, show (0#usize).val = 0 from rfl, ↓reduceIte,
      emptyExtra, Array.repeat_val, List.getElem_replicate, decode_empty, implies_true]
  have hn : extra.val ≠ 0 := by scalar_tac
  simp only [hn, ↓reduceIte]
  split
  · have h : s.memo.extra.val.length ≤ extra.val - 1 := by scalar_tac
    simp only [WP.spec_ok, List.getElem?_eq_none h, Option.getD_none, emptyExtra,
      Array.repeat_val, List.getElem_replicate, decode_empty, implies_true]
  have h : extra.val - 1 < s.memo.extra.val.length := by scalar_tac
  step as ⟨j, hj⟩
  step as ⟨er, her⟩
  step as ⟨k, hk⟩
  step as ⟨slot, hs⟩
  step with decode_memo_spec as ⟨v, hv⟩
  simp only [hv, hs, her, hj, hk, hi, List.getElem?_eq_getElem h, Option.getD_some]

end seedbed_python.parser
