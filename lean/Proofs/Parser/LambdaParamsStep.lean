import Proofs.Parser.LambdaParametersRule
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem parse_lambda_params_eq :
    lambda.parse_lambda_params = viaDescend lambda.parse_lambda_parameters := by
  funext src s pos x
  unfold lambda.parse_lambda_params viaDescend
  rfl

theorem lambda_params_body (st : Spec.Stubs) :
    (Spec.grammar st).body .lambda_params = .choice ([] ++ [passAlt .lambda_parameters]) := rfl

theorem lambda_params_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .lambda_params = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem lambda_params_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p q : Nat) (v : Spec.Node) :
    (Spec.grammar st).action src toks .lambda_params p q (.alt 0 (.seq [.val (.node v)])) = .node v := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.lambdaParamsAction]

theorem lambda_params_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize)
    (hP : RuleSpec st toks src .lambda_parameters lambda.parse_lambda_parameters x) :
    RawSpec st toks src .lambda_params lambda.parse_lambda_parameters x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .lambda_params _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _ (pass_alt st toks src seeds
      .lambda_params .lambda_parameters 0 _ pos x _
      (fun q v => lambda_params_actions st _ pos.val q v)
      (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) hP))
  rw [chain_run st _ _ .lambda_params pos.val [] (passAlt .lambda_parameters)
    (lambda_params_not_leftRec st) (lambda_params_body st) n]
  rfl

theorem parse_lambda_params_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize)
    (hP : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .lambda_parameters lambda.parse_lambda_parameters c) :
    RuleSpec st toks src .lambda_params lambda.parse_lambda_params b := by
  rw [parse_lambda_params_eq]
  exact desc_rule_step st toks src .lambda_params lambda.parse_lambda_parameters b
    (fun c hc => lambda_params_raw_step st toks src c (hP c hc))

end seedbed_python.parser
