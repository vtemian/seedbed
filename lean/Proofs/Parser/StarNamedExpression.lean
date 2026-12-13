import Proofs.Parser.StarExpression
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def starNamedBody : RuleFn := orElse starAlt expression.parse_named_expression

theorem parse_star_named_expression_eq :
    expression.parse_star_named_expression = viaDescend starNamedBody := by
  funext src s pos x
  unfold expression.parse_star_named_expression viaDescend starNamedBody orElse
  rw [starred_eq]
  rfl

theorem star_named_expression_body :
    ∀ st : Spec.Stubs, (Spec.grammar st).body .star_named_expression =
      .choice ([preAlt .Star .bitwise_or] ++ [passAlt .named_expression]) := fun _ => rfl

theorem star_named_expression_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .star_named_expression = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem star_named_expression_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (hr : Room toks) (x : Usize)
    (hB : RuleSpec st toks src .bitwise_or expression.parse_bitwise_or x)
    (hN : RuleSpec st toks src .named_expression expression.parse_named_expression x) :
    RawSpec st toks src .star_named_expression starNamedBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold starNamedBody
  refine raw_of_alt st toks src seeds .star_named_expression _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec st toks src seeds pos x starAlt _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (preAlt .Star .bitwise_or))
      (prefix_alt st toks src seeds .star_named_expression .bitwise_or 0 expression.parse_bitwise_or .Star _ _
        pos x _ (Or.inl rfl)
        (fun l id operand range v hid hv => starred_means l id operand range v hid hv)
        (fun q v => by simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
          Spec.starNamedExpressionAction])
        hfit he hr hp (by scalar_tac) hB)
      (last_spec st toks src seeds pos x _ _ _ 1 _ (pass_alt st toks src seeds
        .star_named_expression .named_expression 1 _ pos x _
        (fun q v => by simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
          Spec.starNamedExpressionAction, Spec.passOn])
        (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) hN)))
  rw [chain_run st _ _ .star_named_expression pos.val [preAlt .Star .bitwise_or]
    (passAlt .named_expression) (star_named_expression_not_leftRec st) (star_named_expression_body st) n]
  rfl

theorem parse_star_named_expression_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hB : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .bitwise_or expression.parse_bitwise_or c)
    (hN : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .named_expression expression.parse_named_expression c) :
    RuleSpec st toks src .star_named_expression expression.parse_star_named_expression b := by
  rw [parse_star_named_expression_eq]
  exact desc_rule_step st toks src .star_named_expression starNamedBody b
    (fun c hc => star_named_expression_raw_step st toks src hr c (hB c hc) (hN c hc))

end seedbed_python.parser
