import Proofs.Parser.ParamDefaultThen
import Proofs.Parser.LambdaFollowAlt
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem param_default_then_eq (src : Slice U8) (s : Parser) (pos b : Usize) (follow : lambda.Follow) :
    lambda.param_default_then src s pos b follow =
      defaultThenK lambdaKit lambda.parse_lambda_param follow src s pos b := by
  unfold lambda.param_default_then defaultThenK
  rfl

end seedbed_python.parser
