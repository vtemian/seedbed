import Proofs.Parser.BranchSpec
import Proofs.Parser.FstringOpt
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem ev_optref_fail (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) {x : Spec.Res Spec.Value}
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) src toks n [] p N) .fail)
    (h : Eventually (fun n => SQ st src toks n rest (acc ++ [.opt none]) p) x) :
    Eventually (fun n => SQ st src toks n (.opt (.ref N) :: rest) acc p) x := by
  simp only [SQ_opt_ref]
  exact eventually_bind (G := fun n r => fsOptRefK st src toks n rest acc p r) hev h

theorem ev_optref_error (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat)
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) src toks n [] p N) .error) :
    Eventually (fun n => SQ st src toks n (.opt (.ref N) :: rest) acc p) .error := by
  simp only [SQ_opt_ref]
  exact eventually_bind (G := fun n r => fsOptRefK st src toks n rest acc p r) hev
    (eventually_const (fun _ => rfl))

theorem optref_none_at (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p f : Nat)
    (h : Spec.run (Spec.grammar st) src toks f [] p N = none) :
    SQ st src toks f (.opt (.ref N) :: rest) acc p = none := by
  rw [SQ_opt_ref, h]
  rfl

theorem ev_branch_ok (kw : token.TokenKind) (pos tv_e1 : Nat) (tv : Spec.Node) (bs : List Spec.Node)
    (rest : List (Spec.Peg Spec.Rule)) {x : Spec.Res Spec.Value} (e2 : Nat)
    (hk0 : Spec.kindAt toks pos = some kw)
    (hsa : SpecAns st src toks .named_expression (pos + 1) (.matched (.node tv) tv_e1))
    (hkC : Spec.kindAt toks tv_e1 = some .Colon)
    (hsb : SpecAns st src toks .block (tv_e1 + 1) (.matched (.nodes bs) e2))
    (h : Eventually (fun n => SQ st src toks n rest
      [.tok pos, .val (.node tv), .tok tv_e1, .val (.nodes bs)] e2) x) :
    Eventually (fun n => SQ st src toks n
      (.tok kw :: .ref .named_expression :: .tok .Colon :: .ref .block :: rest) [] pos) x :=
  ev_tok_yes st src toks kw _ _ pos hk0 (ev_ref_ok st src toks .named_expression _ _ _ _ _ (ev_run hsa)
    (ev_tok_yes st src toks .Colon _ _ tv_e1 hkC (ev_ref_ok st src toks .block _ _ _ _ _ (ev_run hsb) h)))

theorem sq_branch_ok_none (kw : token.TokenKind) (pos tv_e1 : Nat) (tv : Spec.Node) (bs : List Spec.Node)
    (rest : List (Spec.Peg Spec.Rule)) (e2 f : Nat)
    (hk0 : Spec.kindAt toks pos = some kw)
    (hsa : SpecAns st src toks .named_expression (pos + 1) (.matched (.node tv) tv_e1))
    (hkC : Spec.kindAt toks tv_e1 = some .Colon)
    (hsb : SpecAns st src toks .block (tv_e1 + 1) (.matched (.nodes bs) e2))
    (h : SQ st src toks f rest [.tok pos, .val (.node tv), .tok tv_e1, .val (.nodes bs)] e2 = none) :
    SQ st src toks f (.tok kw :: .ref .named_expression :: .tok .Colon :: .ref .block :: rest) [] pos = none :=
  sq_tok_none st src toks kw _ _ pos f hk0 (sq_ref_ok_none st src toks .named_expression _ _ _ _ _ f
    (ev_run hsa) (sq_tok_none st src toks .Colon _ _ tv_e1 f hkC
      (sq_ref_ok_none st src toks .block _ _ _ _ _ f (ev_run hsb) h)))

end

def whileAlt : Spec.Peg Spec.Rule :=
  .seq [.tok .KwWhile, .ref .named_expression, .tok .Colon, .ref .block, .opt (.ref .else_block)]

def whileBody : RuleFn := fun source state pos val => do
  let (r1, state1) ← compound.branch source state pos val token.TokenKind.KwWhile
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none =>
      let r2 ← no_match tree.NodeId
      ok (r2, state1)
    | some head => do
      let (r2, state2) ← compound.parse_else_block source state1 head.«end» val
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        match val2 with
        | none =>
          let s := alloc.vec.Vec.deref (alloc.vec.Vec.new tree.NodeId)
          compound.finish_while state2 pos head.value s head.«end»
        | some hit =>
          let s := alloc.vec.Vec.deref hit.value
          compound.finish_while state2 pos head.value s hit.«end»
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
        ok (r3, state2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

theorem parse_while_stmt_eq : compound.parse_while_stmt = viaDescend whileBody := by
  funext src s pos x
  unfold compound.parse_while_stmt viaDescend whileBody
  rfl

theorem while_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p q a b : Nat) (tv : Spec.Node)
    (bs os : List Spec.Node) :
    (Spec.grammar st).action src toks .while_stmt p q
      (.alt 0 (.seq [.tok a, .val (.node tv), .tok b, .val (.nodes bs), .opt none])) =
        .node (.whileStmt tv bs [] (Spec.extra toks p q)) ∧
    (Spec.grammar st).action src toks .while_stmt p q
      (.alt 0 (.seq [.tok a, .val (.node tv), .tok b, .val (.nodes bs), .opt (some (.val (.nodes os)))])) =
        .node (.whileStmt tv bs os (Spec.extra toks p q)) := by
  constructor <;>
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.whileStmtAction]

theorem while_body (st : Spec.Stubs) : (Spec.grammar st).body .while_stmt =
    .choice ([] ++ [whileAlt]) := rfl

theorem while_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .while_stmt = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

end seedbed_python.parser
