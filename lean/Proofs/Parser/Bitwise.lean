import Proofs.Parser.Binary
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def bitwise_andAlts : List BinAlt :=
  [⟨.BitwiseAnd, .Amper, .BitAnd⟩]

theorem parse_bitwise_and_eq : expression.parse_bitwise_and = parseLR .BitwiseAnd := by
  funext src s pos x
  unfold expression.parse_bitwise_and parseLR
  rfl

theorem bitwise_and_raw_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .BitwiseAnd = rawChain expression.parse_shift_expr bitwise_andAlts src s pos x := by
  unfold memo_dispatch expression.bitwise_and_raw
  rfl

theorem bitwise_and_alts_ok : ∀ a ∈ bitwise_andAlts, AltOk .BitwiseAnd expression.parse_shift_expr a := by
  intro a ha
  simp only [bitwise_andAlts, List.mem_cons, List.not_mem_nil, or_false] at ha
  subst ha
  refine ⟨fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, ?_, ?_, ?_⟩ <;>
    simp [expression.binary_left, expression.binary_right, expression.binary_token,
      expression.binary_operator, parse_bitwise_and_eq, BinKind]

theorem parse_bitwise_and_step (st : Spec.Stubs)
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize) (hr : Room toks)
    (hN : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .shift_expr expression.parse_shift_expr c) :
    RuleSpec st toks src .bitwise_and expression.parse_bitwise_and b := by
  rw [parse_bitwise_and_eq]
  exact bin_rule_step st toks src b .BitwiseAnd .shift_expr expression.parse_shift_expr (bitwise_andAlts.map (·.bop)) bitwise_andAlts
    bitwise_and_raw_eq rfl rfl (fun _ _ _ _ _ => rfl)
    (by simp [grammar_leader, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leader, specRule])
    (by simp [specRule]) (by simp [rank, specRule]) bitwise_and_alts_ok (fun j => by rw [Nat.zero_add])
    (by simp [specRule, Spec.Rule.leftRecursive])
    (by simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, specRule, Spec.Rule.leftRecursive])
    hr hN

def bitwise_xorAlts : List BinAlt :=
  [⟨.BitwiseXor, .Circumflex, .BitXor⟩]

theorem parse_bitwise_xor_eq : expression.parse_bitwise_xor = parseLR .BitwiseXor := by
  funext src s pos x
  unfold expression.parse_bitwise_xor parseLR
  rfl

theorem bitwise_xor_raw_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .BitwiseXor = rawChain expression.parse_bitwise_and bitwise_xorAlts src s pos x := by
  unfold memo_dispatch expression.bitwise_xor_raw
  rfl

theorem bitwise_xor_alts_ok : ∀ a ∈ bitwise_xorAlts, AltOk .BitwiseXor expression.parse_bitwise_and a := by
  intro a ha
  simp only [bitwise_xorAlts, List.mem_cons, List.not_mem_nil, or_false] at ha
  subst ha
  refine ⟨fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, ?_, ?_, ?_⟩ <;>
    simp [expression.binary_left, expression.binary_right, expression.binary_token,
      expression.binary_operator, parse_bitwise_xor_eq, BinKind]

theorem parse_bitwise_xor_step (st : Spec.Stubs)
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize) (hr : Room toks)
    (hN : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .bitwise_and expression.parse_bitwise_and c) :
    RuleSpec st toks src .bitwise_xor expression.parse_bitwise_xor b := by
  rw [parse_bitwise_xor_eq]
  exact bin_rule_step st toks src b .BitwiseXor .bitwise_and expression.parse_bitwise_and (bitwise_xorAlts.map (·.bop)) bitwise_xorAlts
    bitwise_xor_raw_eq rfl rfl (fun _ _ _ _ _ => rfl)
    (by simp [grammar_leader, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leader, specRule])
    (by simp [specRule]) (by simp [rank, specRule]) bitwise_xor_alts_ok (fun j => by rw [Nat.zero_add])
    (by simp [specRule, Spec.Rule.leftRecursive])
    (by simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, specRule, Spec.Rule.leftRecursive])
    hr hN

def bitwise_orAlts : List BinAlt :=
  [⟨.BitwiseOr, .Vbar, .BitOr⟩]

theorem parse_bitwise_or_eq : expression.parse_bitwise_or = parseLR .BitwiseOr := by
  funext src s pos x
  unfold expression.parse_bitwise_or parseLR
  rfl

theorem bitwise_or_raw_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .BitwiseOr = rawChain expression.parse_bitwise_xor bitwise_orAlts src s pos x := by
  unfold memo_dispatch expression.bitwise_or_raw
  rfl

theorem bitwise_or_alts_ok : ∀ a ∈ bitwise_orAlts, AltOk .BitwiseOr expression.parse_bitwise_xor a := by
  intro a ha
  simp only [bitwise_orAlts, List.mem_cons, List.not_mem_nil, or_false] at ha
  subst ha
  refine ⟨fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, ?_, ?_, ?_⟩ <;>
    simp [expression.binary_left, expression.binary_right, expression.binary_token,
      expression.binary_operator, parse_bitwise_or_eq, BinKind]

theorem parse_bitwise_or_step (st : Spec.Stubs)
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize) (hr : Room toks)
    (hN : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .bitwise_xor expression.parse_bitwise_xor c) :
    RuleSpec st toks src .bitwise_or expression.parse_bitwise_or b := by
  rw [parse_bitwise_or_eq]
  exact bin_rule_step st toks src b .BitwiseOr .bitwise_xor expression.parse_bitwise_xor (bitwise_orAlts.map (·.bop)) bitwise_orAlts
    bitwise_or_raw_eq rfl rfl (fun _ _ _ _ _ => rfl)
    (by simp [grammar_leader, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leader, specRule])
    (by simp [specRule]) (by simp [rank, specRule]) bitwise_or_alts_ok (fun j => by rw [Nat.zero_add])
    (by simp [specRule, Spec.Rule.leftRecursive])
    (by simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, specRule, Spec.Rule.leftRecursive])
    hr hN

end seedbed_python.parser
