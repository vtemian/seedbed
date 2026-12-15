import Proofs.Parser.TupleRule
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def subjectTail (state1 : Parser) (body : alloc.vec.Vec tree.NodeId) (pos after : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let s := alloc.vec.Vec.deref body
  let (r2, state2) ← action.add_list state1 s
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue val2 =>
    action.finish state2 (tree.NodeKind.Expr (tree.Expr.Tuple val2 tree.ExprContext.Load)) pos after
  | core.ops.control_flow.ControlFlow.Break residual => do
    let r3 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r3, state2)

def subjectTupleBody : RuleFn := fun source state pos val => do
  let (r1, state1) ← expression.tuple_items source state pos val
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none => do
      let r2 ← no_match tree.NodeId
      ok (r2, state1)
    | some hit => subjectTail state1 hit.value pos hit.«end»
  | core.ops.control_flow.ControlFlow.Break residual => do
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

macro "sj_simp" : tactic => `(tactic| simp [no_match, core.result.Result.Insts.CoreOpsTry.branch,
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])

macro "sj_simp_m" : tactic => `(tactic| simp [no_match, matched, core.result.Result.Insts.CoreOpsTry.branch,
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])

theorem subject_tuple_eq : pattern.subject_tuple = subjectTupleBody := by
  funext src s pos x
  unfold pattern.subject_tuple subjectTupleBody expression.tuple_items subjectTail
  simp only [Std.bind_assoc]
  refine congrArg _ (funext fun p => ?_)
  obtain ⟨r, state1⟩ := p
  simp
  refine congrArg _ (funext fun cf => ?_)
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e => sj_simp
  | Continue val =>
    cases val with
    | none => sj_simp
    | some first =>
      simp only [Std.bind_assoc]
      refine congrArg _ (funext fun b => ?_)
      split
      · simp only [Std.bind_assoc]
        refine congrArg _ (funext fun i => ?_)
        refine congrArg _ (funext fun p => ?_)
        obtain ⟨r1, state2⟩ := p
        simp
        refine congrArg _ (funext fun cf1 => ?_)
        cases cf1 with
        | Break residual =>
          cases residual with
          | Ok y => exact nomatch y
          | Err e => sj_simp
        | Continue val1 =>
          cases val1 with
          | none =>
            sj_simp_m
            rfl
          | some rest =>
            sj_simp_m
            rfl
      · sj_simp

end seedbed_python.parser
