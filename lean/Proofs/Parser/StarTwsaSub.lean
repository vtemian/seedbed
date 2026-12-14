import Proofs.Parser.StarTwsaAttr
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def subTail2 (ctx : tree.ExprContext) : Hit tree.NodeId → RuleFn := fun value src state1 pos budget => do
  let b ← parser.«at» state1 value.«end» token.TokenKind.Lsqb
  if b
  then
    let i ← value.«end» + 1#usize
    let (r1, state2) ← expression.parse_slices src state1 i budget
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match val1 with
      | none =>
        let r2 ← no_match tree.NodeId
        ok (r2, state2)
      | some slice =>
        let b1 ← parser.«at» state2 slice.«end» token.TokenKind.Rsqb
        if b1
        then
          let i1 ← slice.«end» + 1#usize
          let (r2, state3) ← target.followed_by_lookahead src state2 i1 budget
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            if val2
            then
              let r3 ← no_match tree.NodeId
              ok (r3, state3)
            else
              action.finish state3 (tree.NodeKind.Expr (tree.Expr.Subscript value.value slice.value ctx)) pos i1
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
            ok (r3, state3)
        else
          let r2 ← no_match tree.NodeId
          ok (r2, state2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r2, state2)
  else
    let r1 ← no_match tree.NodeId
    ok (r1, state1)

def subBody (ctx : tree.ExprContext) : RuleFn := refThen target.parse_t_primary (subTail2 ctx)

theorem subscript_eq' (ctx : tree.ExprContext) (src : Slice U8) (s : Parser) (pos x : Usize) :
    target.subscript_target src s pos x ctx = subBody ctx src s pos x := by
  unfold target.subscript_target subBody refThen subTail2
  rfl

def subAlt : Spec.Peg Spec.Rule :=
  .seq [.ref .t_primary, .tok .Lsqb, .ref .slices, .tok .Rsqb, .notAhead (.ref .t_lookahead)]

theorem subActionHolds (st : Spec.Stubs) (toks : List Spec.Tok) (p q k j : Nat) (a b : Spec.Node) :
    (Spec.grammar st).action src toks .target_with_star_atom p q
      (.alt 1 (.seq [.val (.node a), .tok k, .val (.node b), .tok j, .empty])) =
      .node (.subscript a b .Store (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.targetWithStarAtomAction]

end seedbed_python.parser
