import Proofs.Parser.KvRules
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def commaG (which : pattern.PairItem) : PairFnT KvT := fun source state pos budget => do
  let b ← parser.«at» state pos token.TokenKind.Comma
  if b
  then
    let i ← pos + 1#usize
    pattern.parse_pair_item source state i budget which
  else
    let r ← no_match KvT
    ok (r, state)

def pairLoopBody (which : pattern.PairItem) (source : Slice U8) (state : Parser) (budget : Usize)
    (sequence : display.PairSequence) : Result (core.result.Result display.PairSequence error.ParseError × Parser) := do
  let (r, state1) ← commaG which source state sequence.«end» budget
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none => ok (core.result.Result.Ok sequence, state1)
    | some hit =>
      if hit.«end» > sequence.«end»
      then
        let (o, ni) := hit.value
        let v ← alloc.vec.Vec.push sequence.keys o
        let v1 ← alloc.vec.Vec.push sequence.values ni
        pattern.repeat_pair_item_loop source state1 budget which
          { keys := v, values := v1, «end» := hit.«end» }
      else ok (core.result.Result.Ok sequence, state1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        display.PairSequence (core.convert.FromSame error.ParseError) residual
    ok (r1, state1)

theorem pair_loop_unfold (which : pattern.PairItem) (source : Slice U8) (state : Parser) (budget : Usize)
    (sequence : display.PairSequence) :
    pattern.repeat_pair_item_loop source state budget which sequence =
      pairLoopBody which source state budget sequence := by
  conv_lhs => unfold pattern.repeat_pair_item_loop
  unfold pairLoopBody commaG
  simp only [Std.bind_assoc]
  congr 1
  funext b
  cases b
  · simp [no_match, core.result.Result.Insts.CoreOpsTry.branch]
  · simp only [Std.bind_assoc, ↓reduceIte]
    rfl

end seedbed_python.parser
