import Proofs.Parser.LambdaDefBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def lambdefTail (source : Slice U8) (state1 : Parser) (params : Option tree.NodeId)
    (colon pos i budget : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let b1 ← parser.«at» state1 colon token.TokenKind.Colon
  if b1
  then
    let i1 ← colon + 1#usize
    let (r2, state2) ← expression.parse_expression source state1 i1 budget
    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf2 with
    | core.ops.control_flow.ControlFlow.Continue val2 =>
      match val2 with
      | none => let r3 ← no_match tree.NodeId
                ok (r3, state2)
      | some body =>
        match params with
        | none =>
          let (r3, state3) ← action.empty_arguments state2 i
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            action.finish state3 (tree.NodeKind.Expr (tree.Expr.Lambda val3 body.value)) pos body.«end»
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
            ok (r4, state3)
        | some args =>
          action.finish state2 (tree.NodeKind.Expr (tree.Expr.Lambda args body.value)) pos body.«end»
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r3, state2)
  else
    let r2 ← no_match tree.NodeId
    ok (r2, state1)

def lambdefBody : RuleFn := fun source state pos val => do
  let b ← parser.«at» state pos token.TokenKind.KwLambda
  if b
  then
    let i ← pos + 1#usize
    let (r1, state1) ← lambda.parse_lambda_params source state i val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (params, colon) ←
        match val1 with
        | none => ok (none, i)
        | some hit => ok (some hit.value, hit.«end»)
      lambdefTail source state1 params colon pos i val
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r2, state1)
  else
    let r1 ← no_match tree.NodeId
    ok (r1, state)

theorem parse_lambdef_eq : expression.parse_lambdef = viaDescend lambdefBody := by
  funext src s pos x
  unfold expression.parse_lambdef viaDescend lambdefBody lambdefTail
  rfl

end seedbed_python.parser
