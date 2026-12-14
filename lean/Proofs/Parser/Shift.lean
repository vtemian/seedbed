import Proofs.Parser.Binary
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def shift_exprAlts : List BinAlt :=
  [⟨.LeftShift, .LeftShift, .LShift⟩, ⟨.RightShift, .RightShift, .RShift⟩]

theorem parse_shift_expr_eq : expression.parse_shift_expr = parseLR .ShiftExpr := by
  funext src s pos x
  unfold expression.parse_shift_expr parseLR
  rfl

theorem shift_expr_raw_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .ShiftExpr = rawChain expression.parse_sum shift_exprAlts src s pos x := by
  unfold memo_dispatch expression.shift_expr_raw
  rfl

theorem shift_expr_alts_ok : ∀ a ∈ shift_exprAlts, AltOk .ShiftExpr expression.parse_sum a := by
  intro a ha
  simp only [shift_exprAlts, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;>
    refine ⟨fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, ?_, ?_, ?_⟩ <;>
    simp [expression.binary_left, expression.binary_right, expression.binary_token,
      expression.binary_operator, parse_shift_expr_eq, BinKind]

theorem parse_shift_expr_step (st : Spec.Stubs)
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize) (hr : Room toks)
    (hN : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .sum expression.parse_sum c) :
    RuleSpec st toks src .shift_expr expression.parse_shift_expr b := by
  rw [parse_shift_expr_eq]
  exact bin_rule_step st toks src b .ShiftExpr .sum expression.parse_sum (shift_exprAlts.map (·.bop)) shift_exprAlts
    shift_expr_raw_eq rfl rfl (fun _ _ _ _ _ => rfl)
    (by simp [grammar_leader, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leader, specRule])
    (by simp [specRule]) (by simp [rank, specRule]) shift_expr_alts_ok (fun j => by rw [Nat.zero_add])
    (by simp [specRule, Spec.Rule.leftRecursive])
    (by simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, specRule, Spec.Rule.leftRecursive])
    hr hN

end seedbed_python.parser
