import Proofs.Parser.LambdaDefaultStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def type_param_boundBody : RuleFn := tokThen .Colon expression.parse_expression

theorem parse_type_param_bound_eq : type_param.parse_type_param_bound = viaDescend type_param_boundBody := by
  funext src s pos x
  unfold type_param.parse_type_param_bound viaDescend type_param_boundBody tokThen
  rfl

theorem type_param_bound_body (st : Spec.Stubs) : (Spec.grammar st).body .type_param_bound =
    .choice ([] ++ [preAlt .Colon .expression]) := rfl

theorem type_param_bound_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .type_param_bound = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem type_param_bound_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize) (hE : RuleSpec st toks src .expression expression.parse_expression x) :
    RawSpec st toks src .type_param_bound type_param_boundBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold type_param_boundBody
  refine raw_of_alt st toks src seeds .type_param_bound _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (tok_pass_alt st toks src seeds .type_param_bound .expression 0 _ .Colon pos x _
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp)
        (fun q e v => by simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
          Spec.typeParamDefaultAction])
        (SeedsFit.later hfit (by scalar_tac)) he (by scalar_tac) hE))
  rw [chain_run st _ _ .type_param_bound pos.val [] (preAlt .Colon .expression) (type_param_bound_not_leftRec st)
    (type_param_bound_body st) n]
  rfl

theorem parse_type_param_bound_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (_hr : Room toks)
    (hE : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .expression expression.parse_expression c) :
    RuleSpec st toks src .type_param_bound type_param.parse_type_param_bound b := by
  rw [parse_type_param_bound_eq]
  exact desc_rule_step st toks src .type_param_bound type_param_boundBody b (fun c hc => type_param_bound_raw_step st toks src c (hE c hc))

def type_param_defaultBody : RuleFn := tokThen .Equal expression.parse_expression

theorem parse_type_param_default_eq : type_param.parse_type_param_default = viaDescend type_param_defaultBody := by
  funext src s pos x
  unfold type_param.parse_type_param_default viaDescend type_param_defaultBody tokThen
  rfl

theorem type_param_default_body (st : Spec.Stubs) : (Spec.grammar st).body .type_param_default =
    .choice ([] ++ [preAlt .Equal .expression]) := rfl

theorem type_param_default_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .type_param_default = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem type_param_default_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize) (hE : RuleSpec st toks src .expression expression.parse_expression x) :
    RawSpec st toks src .type_param_default type_param_defaultBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold type_param_defaultBody
  refine raw_of_alt st toks src seeds .type_param_default _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (tok_pass_alt st toks src seeds .type_param_default .expression 0 _ .Equal pos x _
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp)
        (fun q e v => by simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
          Spec.typeParamDefaultAction])
        (SeedsFit.later hfit (by scalar_tac)) he (by scalar_tac) hE))
  rw [chain_run st _ _ .type_param_default pos.val [] (preAlt .Equal .expression) (type_param_default_not_leftRec st)
    (type_param_default_body st) n]
  rfl

theorem parse_type_param_default_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (_hr : Room toks)
    (hE : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .expression expression.parse_expression c) :
    RuleSpec st toks src .type_param_default type_param.parse_type_param_default b := by
  rw [parse_type_param_default_eq]
  exact desc_rule_step st toks src .type_param_default type_param_defaultBody b (fun c hc => type_param_default_raw_step st toks src c (hE c hc))

def type_param_starred_defaultBody : RuleFn := tokThen .Equal expression.parse_star_expression

theorem parse_type_param_starred_default_eq : type_param.parse_type_param_starred_default = viaDescend type_param_starred_defaultBody := by
  funext src s pos x
  unfold type_param.parse_type_param_starred_default viaDescend type_param_starred_defaultBody tokThen
  rfl

theorem type_param_starred_default_body (st : Spec.Stubs) : (Spec.grammar st).body .type_param_starred_default =
    .choice ([] ++ [preAlt .Equal .star_expression]) := rfl

theorem type_param_starred_default_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .type_param_starred_default = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem type_param_starred_default_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize) (hE : RuleSpec st toks src .star_expression expression.parse_star_expression x) :
    RawSpec st toks src .type_param_starred_default type_param_starred_defaultBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold type_param_starred_defaultBody
  refine raw_of_alt st toks src seeds .type_param_starred_default _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (tok_pass_alt st toks src seeds .type_param_starred_default .star_expression 0 _ .Equal pos x _
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp)
        (fun q e v => by simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
          Spec.typeParamDefaultAction])
        (SeedsFit.later hfit (by scalar_tac)) he (by scalar_tac) hE))
  rw [chain_run st _ _ .type_param_starred_default pos.val [] (preAlt .Equal .star_expression) (type_param_starred_default_not_leftRec st)
    (type_param_starred_default_body st) n]
  rfl

theorem parse_type_param_starred_default_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (_hr : Room toks)
    (hE : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .star_expression expression.parse_star_expression c) :
    RuleSpec st toks src .type_param_starred_default type_param.parse_type_param_starred_default b := by
  rw [parse_type_param_starred_default_eq]
  exact desc_rule_step st toks src .type_param_starred_default type_param_starred_defaultBody b (fun c hc => type_param_starred_default_raw_step st toks src c (hE c hc))

end seedbed_python.parser
