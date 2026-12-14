import Proofs.Parser.LambdaFollowAlt
import Proofs.Parser.LambdaParamStep
import Proofs.Parser.LambdaDefaultStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def noDefaultBody : RuleFn :=
  orElse (thenFn lambda.parse_lambda_param .Comma) (thenFn lambda.parse_lambda_param .Colon)

theorem parse_lambda_param_no_default_eq :
    lambda.parse_lambda_param_no_default = viaDescend noDefaultBody := by
  funext src s pos x
  unfold lambda.parse_lambda_param_no_default viaDescend noDefaultBody orElse thenFn
  rfl

theorem lambda_param_no_default_body (st : Spec.Stubs) :
    (Spec.grammar st).body .lambda_param_no_default =
      .choice ([.seq [.ref .lambda_param, followPeg .Comma]] ++
        [.seq [.ref .lambda_param, followPeg .Colon]]) := rfl

theorem lambda_param_no_default_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .lambda_param_no_default = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem lambda_param_no_default_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (x : Usize)
    (hP : RuleSpec st toks src .lambda_param lambda.parse_lambda_param x) :
    RawSpec st toks src .lambda_param_no_default noDefaultBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold noDefaultBody
  refine raw_of_alt st toks src seeds .lambda_param_no_default _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (.seq [.ref .lambda_param, followPeg .Comma]))
      (then_follow_alt st toks src seeds .lambda_param_no_default .lambda_param 0 _ .Comma pos x
        (fun q e v => by simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
          Spec.lambdaParamNoDefaultAction, followTail])
        _ (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) hP)
      (last_spec st toks src seeds pos x _ _ _ 1 _
        (then_follow_alt st toks src seeds .lambda_param_no_default .lambda_param 1 _ .Colon pos x
          (fun q e v => by simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
            Spec.lambdaParamNoDefaultAction, followTail])
          _ (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) hP)))
  rw [chain_run st _ _ .lambda_param_no_default pos.val [.seq [.ref .lambda_param, followPeg .Comma]]
    (.seq [.ref .lambda_param, followPeg .Colon]) (lambda_param_no_default_not_leftRec st)
    (lambda_param_no_default_body st) n]
  rfl

theorem parse_lambda_param_no_default_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (_hr : Room toks)
    (hP : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .lambda_param lambda.parse_lambda_param c) :
    RuleSpec st toks src .lambda_param_no_default lambda.parse_lambda_param_no_default b := by
  rw [parse_lambda_param_no_default_eq]
  exact desc_rule_step st toks src .lambda_param_no_default noDefaultBody b
    (fun c hc => lambda_param_no_default_raw_step st toks src c (hP c hc))

end seedbed_python.parser
