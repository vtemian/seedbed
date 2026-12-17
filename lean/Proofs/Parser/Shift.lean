import Proofs.Parser.FastBinary
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem parse_shift_expr_step
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize) (hr : Room toks)
    (hN : ∀ c, c.val + 1 = b.val → RuleSpec toks src .sum expression.parse_sum c) :
    RuleSpec toks src .shift_expr expression.parse_shift_expr b := by
  rw [FastBinary.parse_shift_expr_eq]
  exact FastBinary.level_step toks src b .ShiftExpr hr hN

end seedbed_python.parser
