import Proofs.Parser.MemoRow
open Aeneas Aeneas.Std Result seedbed_python.parser

theorem TrOv.seedbed_python.parser.decode_memo.match_1.eq_1 :
    type_of% @seedbed_python.parser.decode_memo.match_1.eq_1 := by
  intro motive h1 h2 h3
  unfold decode_memo.match_1
  dsimp only
  rw [dite_eq_left rfl]

theorem TrOv.seedbed_python.parser.decode_memo.match_1.eq_2 :
    type_of% @seedbed_python.parser.decode_memo.match_1.eq_2 := by
  intro motive h1 h2 h3
  unfold decode_memo.match_1
  dsimp only
  have ne : (4294967294#32 : BitVec 32) ≠ 4294967295#32 := by decide
  rw [dite_eq_right ne, dite_eq_left rfl]
