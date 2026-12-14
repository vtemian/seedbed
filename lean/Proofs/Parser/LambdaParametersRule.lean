import Proofs.Parser.LambdaParamsAlt0
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def paramsBody : RuleFn :=
  orElse lambda.slash_no_default_parameters (orElse lambda.slash_with_default_parameters
    (orElse lambda.plain_parameters (orElse lambda.defaulted_parameters lambda.star_parameters)))

theorem parse_lambda_parameters_eq : lambda.parse_lambda_parameters = viaDescend paramsBody := by
  funext src s pos x
  unfold lambda.parse_lambda_parameters viaDescend paramsBody orElse
  rfl

theorem lambda_parameters_body (st : Spec.Stubs) : (Spec.grammar st).body .lambda_parameters =
    .choice ([paramsAlt0, paramsAlt1, paramsAlt2, paramsAlt3] ++ [paramsAlt4]) := rfl

theorem lambda_parameters_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .lambda_parameters = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem lambda_parameters_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (hr : Room toks) (x : Usize)
    (hS0 : ListSpec st toks src .lambda_slash_no_default lambda.parse_lambda_slash_no_default x)
    (hN : RuleSpec st toks src .lambda_param_no_default lambda.parse_lambda_param_no_default x)
    (hW : SpecG st toks src .lambda_param_with_default lambda.parse_lambda_param_with_default x)
    (hSD : SpecG st toks src .lambda_slash_with_default lambda.parse_lambda_slash_with_default x)
    (hS : SpecG st toks src .lambda_star_etc lambda.parse_lambda_star_etc x) :
    RawSpec st toks src .lambda_parameters paramsBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold paramsBody
  refine raw_of_alt st toks src seeds .lambda_parameters _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec st toks src seeds pos x lambda.slash_no_default_parameters _ _ _
      ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val paramsAlt0)
      (params_alt0 st toks src seeds hr pos x _ (by scalar_tac) he hp hfit hS0 hN hW hS)
      (orElse_spec st toks src seeds pos x lambda.slash_with_default_parameters _ _ _
        ((x.val + 1) / 2 - 1) 1 _
        (cx_mono st (specSrc src) (specToks toks) pos.val paramsAlt1)
        (params_alt1 st toks src seeds hr pos x _ (by scalar_tac) he hp hfit hSD hW hS)
        (orElse_spec st toks src seeds pos x lambda.plain_parameters _ _ _
          ((x.val + 1) / 2 - 1) 2 _
          (cx_mono st (specSrc src) (specToks toks) pos.val paramsAlt2)
          (params_alt2 st toks src seeds hr pos x _ (by scalar_tac) he hp hfit hN hW hS)
          (orElse_spec st toks src seeds pos x lambda.defaulted_parameters _ _ _
            ((x.val + 1) / 2 - 1) 3 _
            (cx_mono st (specSrc src) (specToks toks) pos.val paramsAlt3)
            (params_alt3 st toks src seeds hr pos x _ (by scalar_tac) he hp hfit hW hS)
            (last_spec st toks src seeds pos x _ _ _ 4 _
              (params_alt4 st toks src seeds hr pos x _ (by scalar_tac) he hp hfit hS))))))
  rw [chain_run st _ _ .lambda_parameters pos.val [paramsAlt0, paramsAlt1, paramsAlt2, paramsAlt3]
    paramsAlt4 (lambda_parameters_not_leftRec st) (lambda_parameters_body st) n]
  rfl

theorem parse_lambda_parameters_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hS0 : ∀ c, c.val + 1 = b.val →
      ListSpec st toks src .lambda_slash_no_default lambda.parse_lambda_slash_no_default c)
    (hN : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .lambda_param_no_default lambda.parse_lambda_param_no_default c)
    (hW : ∀ c, c.val + 1 = b.val →
      SpecG st toks src .lambda_param_with_default lambda.parse_lambda_param_with_default c)
    (hSD : ∀ c, c.val + 1 = b.val →
      SpecG st toks src .lambda_slash_with_default lambda.parse_lambda_slash_with_default c)
    (hS : ∀ c, c.val + 1 = b.val →
      SpecG st toks src .lambda_star_etc lambda.parse_lambda_star_etc c) :
    RuleSpec st toks src .lambda_parameters lambda.parse_lambda_parameters b := by
  rw [parse_lambda_parameters_eq]
  exact desc_rule_step st toks src .lambda_parameters paramsBody b
    (fun c hc => lambda_parameters_raw_step st toks src hr c (hS0 c hc) (hN c hc) (hW c hc) (hSD c hc)
      (hS c hc))

end seedbed_python.parser
