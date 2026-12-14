import Proofs.Parser.FstringField
import Proofs.Parser.TstringSpanned
import Proofs.Parser.TstringInterp
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def tiFieldClose2 (source : Slice U8) (state3 : Parser) (pos : Usize) (vend : Usize) (value : tree.NodeId) (debug : Bool)
    (conversion : Option tree.NodeId) (format : Option tree.NodeId) (close : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let b1 ← parser.«at» state3 close token.TokenKind.Rbrace
  if b1
  then do
    let i1 ← string.token_end state3 pos
    let i2 ← string.field_text_end source state3 vend debug
    string.build_interpolation source state3
      { field := { value := value, debug, conversion, format }, text := { start := i1, «end» := i2 },
        «open» := pos, close }
  else do
    let r4 ← no_match tree.NodeId
    ok (r4, state3)

def tiFieldClose (source : Slice U8) (state3 : Parser) (pos : Usize) (vend : Usize) (value : tree.NodeId) (debug : Bool)
    (conversion : Option tree.NodeId) (after_bang : Usize)
    (val3 : Option (Hit tree.NodeId)) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let (format, close) ←
    match val3 with
    | none => ok (none, after_bang)
    | some hit => ok (some hit.value, hit.«end»)
  tiFieldClose2 source state3 pos vend value debug conversion format close

def tiFieldFmt (source : Slice U8) (state2 : Parser) (val : Usize) (pos : Usize) (vend : Usize) (value : tree.NodeId)
    (debug : Bool) (conversion : Option tree.NodeId) (after_bang : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let (r3, state3) ← string.parse_tstring_full_format_spec source state2 after_bang val
  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
  match cf3 with
  | core.ops.control_flow.ControlFlow.Continue val3 =>
    tiFieldClose source state3 pos vend value debug conversion after_bang val3
  | core.ops.control_flow.ControlFlow.Break residual => do
    let r4 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r4, state3)

def tiFieldAfterConv (source : Slice U8) (state2 : Parser) (val : Usize) (pos : Usize) (vend : Usize) (value : tree.NodeId)
    (debug : Bool) (after_equal : Usize) (val2 : Option (Hit tree.NodeId)) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let (conversion, after_bang) ←
    match val2 with
    | none => ok (none, after_equal)
    | some hit => ok (some hit.value, hit.«end»)
  tiFieldFmt source state2 val pos vend value debug conversion after_bang

def tiFieldAfterEq (source : Slice U8) (state1 : Parser) (val : Usize) (pos : Usize) (vend : Usize) (value : tree.NodeId)
    (debug : Bool) (after_equal : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let (r2, state2) ← string.parse_fstring_conversion source state1 after_equal val
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue val2 =>
    tiFieldAfterConv source state2 val pos vend value debug after_equal val2
  | core.ops.control_flow.ControlFlow.Break residual => do
    let r3 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r3, state2)

def tiFieldAfterRhs (source : Slice U8) (state1 : Parser) (val : Usize) (pos : Usize) (value : Hit tree.NodeId) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let debug ← parser.«at» state1 value.«end» token.TokenKind.Equal
  let after_equal ← parser.optional state1 value.«end» token.TokenKind.Equal
  tiFieldAfterEq source state1 val pos value.end value.value debug after_equal

def tiFieldBody : RuleFn := fun source state pos val => do
  let b ← parser.«at» state pos token.TokenKind.Lbrace
  if b
  then
    let i ← pos + 1#usize
    let (r1, state1) ← statement.parse_annotated_rhs source state i val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match val1 with
      | none => do
        let r2 ← no_match tree.NodeId
        ok (r2, state1)
      | some value => tiFieldAfterRhs source state1 val pos value
    | core.ops.control_flow.ControlFlow.Break residual => do
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r2, state1)
  else do
    let r1 ← no_match tree.NodeId
    ok (r1, state)

theorem parse_tstring_replacement_field_eq :
    string.parse_tstring_replacement_field = viaDescend tiFieldBody := by
  funext src s pos x
  unfold string.parse_tstring_replacement_field viaDescend tiFieldBody tiFieldAfterRhs tiFieldAfterEq tiFieldAfterConv tiFieldFmt tiFieldClose tiFieldClose2
  rfl

theorem ti_field_actions (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q : Nat) :
    ∀ t0 v eq conv fmt close,
      (Spec.grammar st).action src toks .tstring_replacement_field p q
        (.alt 0 (.seq [.tok t0, .val (.node v), eq, conv, fmt, .tok close])) =
      .node (Spec.interpolationNode src toks (Spec.extra toks p q) v (Spec.isSome' eq)
        (Spec.optNode conv) (Spec.optNode fmt) close) := by
  intro t0 v eq conv fmt close
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.tstringFieldAction]

def tiFieldAlt : Spec.Peg Spec.Rule :=
  .seq [.tok .Lbrace, .ref .annotated_rhs, .opt (.tok .Equal), .opt (.ref .fstring_conversion),
    .opt (.ref .tstring_full_format_spec), .tok .Rbrace]

theorem ti_field_body (st : Spec.Stubs) : (Spec.grammar st).body .tstring_replacement_field =
    .choice ([] ++ [tiFieldAlt]) := rfl

theorem ti_field_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .tstring_replacement_field = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

end seedbed_python.parser
