import Proofs.Parser.PatClassNode
import Proofs.Parser.PatStageC
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def headS (src : Slice U8) (s : Parser) (pos x : Usize)
    (K : Hit tree.NodeId → Parser → Result AltOut) : Result AltOut :=
  callN pattern.parse_name_or_attr src s pos x (fun cls s1 =>
    tokS s1 cls.«end» token.TokenKind.Lpar (do
      let i ← cls.«end» + 1#usize
      K ⟨cls.value, i⟩ s1))

theorem call_head_eq (src : Slice U8) (s : Parser) (pos x : Usize)
    (K : Hit tree.NodeId → Parser → Result AltOut) :
    callN pattern.class_head src s pos x K = headS src s pos x K := by
  unfold callN headS tokS pattern.class_head
  simp only [Std.bind_assoc]
  congr 1
  funext ⟨r, s1⟩
  cases r with
  | Ok v =>
    cases v with
    | none => simp [core.result.Result.Insts.CoreOpsTry.branch, no_match]
    | some hit =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, no_match, matched]
      refine congrArg (fun k => Std.bind (parser.«at» s1 hit.«end» token.TokenKind.Lpar) k) ?_
      funext b
      by_cases hb : b = true
      · simp [hb]
      · simp [hb]
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end seedbed_python.parser
