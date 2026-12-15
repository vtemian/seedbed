import Proofs.Parser.LambdaDefaultStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def doubleStarPatternBody : RuleFn := tokThen .DoubleStar pattern.parse_pattern_capture_target

theorem parse_double_star_pattern_eq :
    pattern.parse_double_star_pattern = viaDescend doubleStarPatternBody := by
  funext src s pos x
  unfold pattern.parse_double_star_pattern viaDescend doubleStarPatternBody tokThen
  rfl

theorem double_star_pattern_body (st : Spec.Stubs) : (Spec.grammar st).body .double_star_pattern =
    .choice ([] ++ [preAlt .DoubleStar .pattern_capture_target]) := rfl

theorem double_star_pattern_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .double_star_pattern = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem double_star_pattern_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (x : Usize)
    (hT : RuleSpec st toks src .pattern_capture_target pattern.parse_pattern_capture_target x) :
    RawSpec st toks src .double_star_pattern doubleStarPatternBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold doubleStarPatternBody
  refine raw_of_alt st toks src seeds .double_star_pattern _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (tok_pass_alt st toks src seeds .double_star_pattern .pattern_capture_target 0 _ .DoubleStar pos x _
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp)
        (fun q e v => by simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
          Spec.doubleStarPatternAction])
        (SeedsFit.later hfit (by scalar_tac)) he (by scalar_tac) hT))
  rw [chain_run st _ _ .double_star_pattern pos.val [] (preAlt .DoubleStar .pattern_capture_target)
    (double_star_pattern_not_leftRec st) (double_star_pattern_body st) n]
  rfl

theorem parse_double_star_pattern_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize)
    (hT : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .pattern_capture_target pattern.parse_pattern_capture_target c) :
    RuleSpec st toks src .double_star_pattern pattern.parse_double_star_pattern b := by
  rw [parse_double_star_pattern_eq]
  exact desc_rule_step st toks src .double_star_pattern doubleStarPatternBody b
    (fun c hc => double_star_pattern_raw_step st toks src c (hT c hc))

end seedbed_python.parser
