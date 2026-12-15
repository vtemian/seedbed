import Proofs.Parser.LiteralPrefix
import Proofs.Parser.Factor
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def signedRealBody : RuleFn :=
  orElse pattern.parse_real_number
    (prefixFn .Minus (fun v => .Expr (.UnaryOp .USub v)) pattern.parse_real_number)

theorem parse_signed_real_number_eq :
    pattern.parse_signed_real_number = viaDescend signedRealBody := by
  funext src s pos x
  unfold pattern.parse_signed_real_number viaDescend signedRealBody orElse prefixFn pattern.negate
  rfl

theorem signed_real_number_body (st : Spec.Stubs) : (Spec.grammar st).body .signed_real_number =
    .choice ([passAlt .real_number] ++ [preAlt .Minus .real_number]) := rfl

theorem signed_real_number_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .signed_real_number = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem minus_kind (k' : token.TokenKind) :
    k'.read_discriminant = token.TokenKind.Minus.read_discriminant ↔ k' = .Minus := by
  cases k' <;> simp [token.TokenKind.read_discriminant]

theorem signed_real_number_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hR : RuleSpec st toks src .real_number pattern.parse_real_number x) :
    RawSpec st toks src .signed_real_number signedRealBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold signedRealBody
  refine raw_of_alt st toks src seeds .signed_real_number _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (passAlt .real_number))
      (pass_alt st toks src seeds .signed_real_number .real_number 0 _ pos x _
        (fun q v => by simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
          Spec.signedRealNumberAction, Spec.passOn])
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hR)
      (last_spec st toks src seeds pos x _ _ _ 1 _
        (prefix_alt_gen st toks src seeds .signed_real_number .real_number 1 _ .Minus _
          (fun v sp => .unaryOp .USub v sp) pos x _ minus_kind (by simp)
          (fun l id operand range v hid hv => unary_means l id operand .USub range v hid hv)
          (fun q v => by simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
            Spec.signedRealNumberAction, Spec.unary])
          hfit he hr hp (by scalar_tac) hR)))
  rw [chain_run st _ _ .signed_real_number pos.val [passAlt .real_number] (preAlt .Minus .real_number)
    (signed_real_number_not_leftRec st) (signed_real_number_body st) n]
  rfl

theorem parse_signed_real_number_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hR : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .real_number pattern.parse_real_number c) :
    RuleSpec st toks src .signed_real_number pattern.parse_signed_real_number b := by
  rw [parse_signed_real_number_eq]
  exact desc_rule_step st toks src .signed_real_number signedRealBody b
    (fun c hc => signed_real_number_raw_step st toks src hr c (hR c hc))

end seedbed_python.parser
