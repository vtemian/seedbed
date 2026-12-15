import Proofs.Parser.ParamMaybe
import Proofs.Parser.LambdaFollowAlt
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem param_maybe_default_then_eq (src : Slice U8) (s : Parser) (pos b : Usize) (follow : lambda.Follow) :
    lambda.param_maybe_default_then src s pos b follow =
      maybeThenK lambdaKit lambda.parse_lambda_param follow src s pos b := by
  unfold lambda.param_maybe_default_then maybeThenK maybeTailK
  rfl

end seedbed_python.parser
