import Proofs.Parser.ImportFromSolid
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def fromFinish (modf : Option text.TextRange) (state3 : Parser) (val3 : tree.NodeList) (count pos after : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let r4 ← import.level_of count
  let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
  match cf4 with
  | core.ops.control_flow.ControlFlow.Continue val4 =>
    action.finish state3 (tree.NodeKind.Stmt (tree.Stmt.ImportFrom modf val3 (some val4))) pos after
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r5 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r5, state3)

def fromModTail (state2 : Parser) (module : Hit tree.NodeId) (targets : Hit (alloc.vec.Vec tree.NodeId))
    (count pos : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let s := alloc.vec.Vec.deref targets.value
  let (r3, state3) ← action.add_list state2 s
  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
  match cf3 with
  | core.ops.control_flow.ControlFlow.Continue val3 =>
    let tr ← action.node_text_range state3 module.value
    fromFinish (some tr) state3 val3 count pos targets.«end»
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r4 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r4, state3)

def fromDotsTail (state1 : Parser) (targets : Hit (alloc.vec.Vec tree.NodeId)) (count pos : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let s := alloc.vec.Vec.deref targets.value
  let (r2, state2) ← action.add_list state1 s
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue val2 =>
    fromFinish none state2 val2 count pos targets.«end»
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r3, state2)

def fromModFn : RuleFn := fun source state pos budget => do
  let b ← parser.«at» state pos token.TokenKind.KwFrom
  if b
  then
    let i ← pos + 1#usize
    let r ← import.skip_dots state i 0#usize
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (after_dots, count) := val
      let (r1, state1) ← import.parse_dotted_name source state after_dots budget
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        match val1 with
        | none => do
          let r2 ← no_match tree.NodeId
          ok (r2, state1)
        | some module =>
          let b1 ← parser.«at» state1 module.«end» token.TokenKind.KwImport
          if b1
          then
            let i1 ← module.«end» + 1#usize
            let (r2, state2) ← import.parse_import_from_targets source state1 i1 budget
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              match val2 with
              | none => do
                let r3 ← no_match tree.NodeId
                ok (r3, state2)
              | some targets => fromModTail state2 module targets count pos
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
              ok (r3, state2)
          else do
            let r2 ← no_match tree.NodeId
            ok (r2, state1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
        ok (r2, state1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r1, state)
  else do
    let r ← no_match tree.NodeId
    ok (r, state)

def fromDotsFn : RuleFn := fun source state pos budget => do
  let b ← parser.«at» state pos token.TokenKind.KwFrom
  if b
  then
    let i ← pos + 1#usize
    let r ← import.skip_dots state i 0#usize
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (after_dots, count) := val
      if after_dots = i
      then do
        let r1 ← no_match tree.NodeId
        ok (r1, state)
      else
        let b1 ← parser.«at» state after_dots token.TokenKind.KwImport
        if b1
        then
          let i1 ← after_dots + 1#usize
          let (r1, state1) ← import.parse_import_from_targets source state i1 budget
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            match val1 with
            | none => do
              let r2 ← no_match tree.NodeId
              ok (r2, state1)
            | some targets => fromDotsTail state1 targets count pos
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
            ok (r2, state1)
        else do
          let r1 ← no_match tree.NodeId
          ok (r1, state)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r1, state)
  else do
    let r ← no_match tree.NodeId
    ok (r, state)

theorem import_from_module_eq : import.import_from_module = fromModFn := by
  funext src s pos x
  unfold import.import_from_module fromModFn fromModTail fromFinish
  rfl

theorem import_from_dots_eq : import.import_from_dots = fromDotsFn := by
  funext src s pos x
  unfold import.import_from_dots fromDotsFn fromDotsTail fromFinish
  rfl

theorem parse_import_from_eq : import.parse_import_from = viaDescend (orElse fromModFn fromDotsFn) := by
  funext src s pos x
  unfold import.parse_import_from viaDescend orElse
  rw [import_from_module_eq, import_from_dots_eq]
  rfl

end seedbed_python.parser
