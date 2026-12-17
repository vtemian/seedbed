import Proofs.Parser.FastBinary
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem parse_sum_step
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize) (hr : Room toks)
    (hT : ∀ c, c.val + 1 = b.val → RuleSpec toks src .term expression.parse_term c) :
    RuleSpec toks src .sum expression.parse_sum b := by
  rw [FastBinary.parse_sum_eq]
  exact FastBinary.level_step toks src b .Sum hr hT

end seedbed_python.parser
