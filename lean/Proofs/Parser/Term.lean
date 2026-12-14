import Proofs.Parser.Binary
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def termAlts : List BinAlt :=
  [⟨.Multiply, .Star, .Mult⟩, ⟨.Divide, .Slash, .Div⟩, ⟨.FloorDivide, .DoubleSlash, .FloorDiv⟩,
    ⟨.Modulo, .Percent, .Mod⟩, ⟨.MatrixMultiply, .At, .MatMult⟩]

theorem parse_term_eq : expression.parse_term = parseLR .Term := by
  funext src s pos x
  unfold expression.parse_term parseLR
  rfl

theorem term_raw_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .Term = rawChain expression.parse_factor termAlts src s pos x := by
  unfold memo_dispatch expression.term_raw
  rfl

theorem term_alts_ok : ∀ a ∈ termAlts, AltOk .Term expression.parse_factor a := by
  intro a ha
  simp only [termAlts, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, ?_, ?_, ?_⟩ <;>
    simp [expression.binary_left, expression.binary_right, expression.binary_token,
      expression.binary_operator, parse_term_eq, BinKind]

theorem parse_term_step (st : Spec.Stubs)
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize) (hr : Room toks)
    (hF : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .factor expression.parse_factor c) :
    RuleSpec st toks src .term expression.parse_term b := by
  rw [parse_term_eq]
  exact bin_rule_step st toks src b .Term .factor expression.parse_factor (termAlts.map (·.bop)) termAlts
    term_raw_eq rfl rfl (fun _ _ _ _ _ => rfl)
    (by simp [grammar_leader, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leader, specRule])
    (by simp [specRule]) (by simp [rank, specRule]) term_alts_ok (fun j => by rw [Nat.zero_add])
    (by simp [specRule, Spec.Rule.leftRecursive])
    (by simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, specRule, Spec.Rule.leftRecursive])
    hr hF

end seedbed_python.parser
