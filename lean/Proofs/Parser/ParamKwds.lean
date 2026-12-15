import Proofs.Parser.ParamAnnotation
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def defKwdsBody : RuleFn := tokThen .DoubleStar parameter.parse_param_no_default

theorem parse_kwds_eq : parameter.parse_kwds = viaDescend defKwdsBody := by
  funext src s pos x
  unfold parameter.parse_kwds viaDescend defKwdsBody tokThen
  rfl

theorem kwds_body (st : Spec.Stubs) : (Spec.grammar st).body .kwds =
    .choice ([] ++ [preAlt .DoubleStar .param_no_default]) := rfl

theorem kwds_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .kwds = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem kwds_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize)
    (hE : RuleSpec st toks src .param_no_default parameter.parse_param_no_default x) :
    RawSpec st toks src .kwds defKwdsBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold defKwdsBody
  refine raw_of_alt st toks src seeds .kwds _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (tok_pass_alt st toks src seeds .kwds .param_no_default 0 _ .DoubleStar pos x _
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp)
        (fun q e v => by simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
          Spec.lambdaKwdsAction])
        (SeedsFit.later hfit (by scalar_tac)) he (by scalar_tac) hE))
  rw [chain_run st _ _ .kwds pos.val [] (preAlt .DoubleStar .param_no_default) (kwds_not_leftRec st)
    (kwds_body st) n]
  rfl

theorem parse_kwds_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (_hr : Room toks)
    (hE : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .param_no_default parameter.parse_param_no_default c) :
    RuleSpec st toks src .kwds parameter.parse_kwds b := by
  rw [parse_kwds_eq]
  exact desc_rule_step st toks src .kwds defKwdsBody b (fun c hc => kwds_raw_step st toks src c (hE c hc))

end seedbed_python.parser
