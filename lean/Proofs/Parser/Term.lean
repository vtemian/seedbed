import Proofs.Parser.FastBinary
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem parse_term_step
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize) (hr : Room toks)
    (hF : ∀ c, c.val + 1 = b.val → RuleSpec toks src .factor expression.parse_factor c) :
    RuleSpec toks src .term expression.parse_term b := by
  rw [FastBinary.parse_term_eq]
  exact FastBinary.level_step toks src b .Term hr hF

end seedbed_python.parser
