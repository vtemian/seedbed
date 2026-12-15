import Proofs.Parser.LambdaFam
import Proofs.Parser.LambdaParamStep
import Proofs.Parser.LambdaDefaultStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem parse_lambda_param_no_default_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (_hr : Room toks)
    (hP : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .lambda_param lambda.parse_lambda_param c) :
    RuleSpec st toks src .lambda_param_no_default lambda.parse_lambda_param_no_default b :=
  lambdaFam.noDefault_step st toks src b _hr hP

end seedbed_python.parser
