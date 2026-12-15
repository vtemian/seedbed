import Proofs.Parser.LambdaDefaultStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def annotationBody : RuleFn := tokThen .Colon expression.parse_expression

theorem parse_annotation_eq : parameter.parse_annotation = viaDescend annotationBody := by
  funext src s pos x
  unfold parameter.parse_annotation viaDescend annotationBody tokThen
  rfl

theorem annotation_body (st : Spec.Stubs) : (Spec.grammar st).body .annotation =
    .choice ([] ++ [preAlt .Colon .expression]) := rfl

theorem annotation_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .annotation = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem annotation_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize) (hE : RuleSpec st toks src .expression expression.parse_expression x) :
    RawSpec st toks src .annotation annotationBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold annotationBody
  refine raw_of_alt st toks src seeds .annotation _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (tok_pass_alt st toks src seeds .annotation .expression 0 _ .Colon pos x _
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp)
        (fun q e v => by simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
          Spec.annotationAction])
        (SeedsFit.later hfit (by scalar_tac)) he (by scalar_tac) hE))
  rw [chain_run st _ _ .annotation pos.val [] (preAlt .Colon .expression) (annotation_not_leftRec st)
    (annotation_body st) n]
  rfl

theorem parse_annotation_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (_hr : Room toks)
    (hE : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .expression expression.parse_expression c) :
    RuleSpec st toks src .annotation parameter.parse_annotation b := by
  rw [parse_annotation_eq]
  exact desc_rule_step st toks src .annotation annotationBody b (fun c hc => annotation_raw_step st toks src c (hE c hc))

def star_annotationBody : RuleFn := tokThen .Colon expression.parse_star_expression

theorem parse_star_annotation_eq : parameter.parse_star_annotation = viaDescend star_annotationBody := by
  funext src s pos x
  unfold parameter.parse_star_annotation viaDescend star_annotationBody tokThen
  rfl

theorem star_annotation_body (st : Spec.Stubs) : (Spec.grammar st).body .star_annotation =
    .choice ([] ++ [preAlt .Colon .star_expression]) := rfl

theorem star_annotation_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .star_annotation = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem star_annotation_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize) (hE : RuleSpec st toks src .star_expression expression.parse_star_expression x) :
    RawSpec st toks src .star_annotation star_annotationBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold star_annotationBody
  refine raw_of_alt st toks src seeds .star_annotation _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (tok_pass_alt st toks src seeds .star_annotation .star_expression 0 _ .Colon pos x _
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp)
        (fun q e v => by simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
          Spec.annotationAction])
        (SeedsFit.later hfit (by scalar_tac)) he (by scalar_tac) hE))
  rw [chain_run st _ _ .star_annotation pos.val [] (preAlt .Colon .star_expression) (star_annotation_not_leftRec st)
    (star_annotation_body st) n]
  rfl

theorem parse_star_annotation_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (_hr : Room toks)
    (hE : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .star_expression expression.parse_star_expression c) :
    RuleSpec st toks src .star_annotation parameter.parse_star_annotation b := by
  rw [parse_star_annotation_eq]
  exact desc_rule_step st toks src .star_annotation star_annotationBody b (fun c hc => star_annotation_raw_step st toks src c (hE c hc))

end seedbed_python.parser
