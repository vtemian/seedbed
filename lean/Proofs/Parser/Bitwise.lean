import Proofs.Parser.FastBinary
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem parse_bitwise_and_step
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize) (hr : Room toks)
    (hN : ∀ c, c.val + 1 = b.val → RuleSpec toks src .shift_expr expression.parse_shift_expr c) :
    RuleSpec toks src .bitwise_and expression.parse_bitwise_and b := by
  rw [FastBinary.parse_bitwise_and_eq]
  exact FastBinary.level_step toks src b .BitwiseAnd hr hN

theorem parse_bitwise_xor_step
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize) (hr : Room toks)
    (hN : ∀ c, c.val + 1 = b.val → RuleSpec toks src .bitwise_and expression.parse_bitwise_and c) :
    RuleSpec toks src .bitwise_xor expression.parse_bitwise_xor b := by
  rw [FastBinary.parse_bitwise_xor_eq]
  exact FastBinary.level_step toks src b .BitwiseXor hr hN

theorem parse_bitwise_or_step
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize) (hr : Room toks)
    (hN : ∀ c, c.val + 1 = b.val → RuleSpec toks src .bitwise_xor expression.parse_bitwise_xor c) :
    RuleSpec toks src .bitwise_or expression.parse_bitwise_or b := by
  have heq : expression.parse_bitwise_or = viaDescend (memoBody .BitwiseOr) := by
    funext src s pos x
    unfold expression.parse_bitwise_or viaDescend memoBody
    rfl
  rw [heq]
  refine memo_rule_step toks src .BitwiseOr expression.bitwise_or_raw
    (fun _ _ _ _ => by unfold memo_dispatch; rfl) b ?_
  intro c hc
  rw [FastBinary.bitwise_or_raw_eq]
  exact FastBinary.level_raw toks src c .BitwiseOr hr (hN c hc)

end seedbed_python.parser
