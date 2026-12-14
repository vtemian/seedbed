import Proofs.Parser.StarExpression
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def starredExpressionBody : RuleFn :=
  prefixFn .Star (fun v => .Expr (.Starred v .Load)) expression.parse_expression

theorem parse_starred_expression_eq :
    argument.parse_starred_expression = viaDescend starredExpressionBody := by
  funext src s pos x
  unfold argument.parse_starred_expression viaDescend starredExpressionBody prefixFn
  rfl

theorem starred_expression_body :
    ∀ st : Spec.Stubs, (Spec.grammar st).body .starred_expression =
      .choice ([] ++ [preAlt .Star .expression]) := fun _ => rfl

theorem starred_expression_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .starred_expression = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem starred_expression_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hE : RuleSpec st toks src .expression expression.parse_expression x) :
    RawSpec st toks src .starred_expression starredExpressionBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold starredExpressionBody
  refine raw_of_alt st toks src seeds .starred_expression _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (prefix_alt st toks src seeds .starred_expression .expression 0 expression.parse_expression .Star _ _
        pos x _ (Or.inl rfl)
        (fun l id operand range v hid hv => starred_means l id operand range v hid hv)
        (fun q v => by simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
          Spec.starredExpressionAction])
        hfit he hr hp (by scalar_tac) hE))
  rw [chain_run st _ _ .starred_expression pos.val [] (preAlt .Star .expression)
    (starred_expression_not_leftRec st) (starred_expression_body st) n]
  rfl

theorem parse_starred_expression_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hE : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .expression expression.parse_expression c) :
    RuleSpec st toks src .starred_expression argument.parse_starred_expression b := by
  rw [parse_starred_expression_eq]
  exact desc_rule_step st toks src .starred_expression _ b
    (fun c hc => starred_expression_raw_step st toks src hr c (hE c hc))

end seedbed_python.parser
