import Proofs.Parser.LoopTryTotal
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem parse_file_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    statement.parse_file src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_file
  auto_list

end seedbed_python.parser
