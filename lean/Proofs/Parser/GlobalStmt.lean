import Proofs.Parser.NamesLoop
import Proofs.Parser.Raise
import Proofs.Parser.IdList
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def namesAlt (k : token.TokenKind) : Spec.Peg Spec.Rule :=
  .seq [.tok k, .gather (.tok .Comma) (.tok .Name)]

def namesBody (k : token.TokenKind) (mk : tree.IdentifierList → tree.NodeKind) : RuleFn :=
  fun src state pos _ => do
  let b ← parser.«at» state pos k
  if b
  then
    let i ← pos + 1#usize
    let (r1, state1) ← parser.statement.gathered_names state i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      match val with
      | none => do
        let r2 ← parser.no_match tree.NodeId
        ok (r2, state1)
      | some names => parser.action.finish state1 (mk names.list) pos names.«end»
    | core.ops.control_flow.ControlFlow.Break residual => do
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (parser.Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r2, state1)
  else do
    let r1 ← parser.no_match tree.NodeId
    ok (r1, state)

theorem parse_global_stmt_eq : statement.parse_global_stmt =
    viaDescend (namesBody .KwGlobal (fun l => .Stmt (.Global l))) := by
  funext src s pos x
  unfold statement.parse_global_stmt viaDescend namesBody
  rfl

theorem parse_nonlocal_stmt_eq : statement.parse_nonlocal_stmt =
    viaDescend (namesBody .KwNonlocal (fun l => .Stmt (.Nonlocal l))) := by
  funext src s pos x
  unfold statement.parse_nonlocal_stmt viaDescend namesBody
  rfl

theorem global_means (l : View) (id : tree.NodeId) (nl : tree.IdentifierList) (range : text.TextRange)
    (L : List text.TextRange) (hid : id.val = l.nodes.length)
    (hs : slice l.ids nl.start.val nl.len.val = some L) :
    Means (l.push ⟨.Stmt (.Global nl), range⟩) id (.globalStmt L.length (specSpan range)) := by
  refine ⟨1, ?_⟩
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hs]
  rfl

theorem nonlocal_means (l : View) (id : tree.NodeId) (nl : tree.IdentifierList) (range : text.TextRange)
    (L : List text.TextRange) (hid : id.val = l.nodes.length)
    (hs : slice l.ids nl.start.val nl.len.val = some L) :
    Means (l.push ⟨.Stmt (.Nonlocal nl), range⟩) id (.nonlocalStmt L.length (specSpan range)) := by
  refine ⟨1, ?_⟩
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hs]
  rfl

end seedbed_python.parser
