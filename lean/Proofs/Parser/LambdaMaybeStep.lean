import Proofs.Parser.LambdaFam
import Proofs.Parser.LambdaDefaultStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem parse_lambda_param_maybe_default_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (_hr : Room toks)
    (hP : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .lambda_param lambda.parse_lambda_param c)
    (hD : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .default parameter.parse_default c) :
    SpecG st toks src .lambda_param_maybe_default lambda.parse_lambda_param_maybe_default b :=
  lambdaFam.maybe_step st toks src b _hr hP hD

end seedbed_python.parser
