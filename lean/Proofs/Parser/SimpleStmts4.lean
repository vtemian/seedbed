import Proofs.Parser.SimpleStmts3
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def simpleStmtsBody : ListFn := fun source state pos val => do
  let (r1, state1) ← statement.simple_stmts_single source state pos val
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none => statement.simple_stmts_gathered source state1 pos val
    | some hit =>
      let r2 ← parser.matched hit.value hit.«end»
      ok (r2, state1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit (alloc.vec.Vec tree.NodeId))) (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

theorem parse_simple_stmts_eq : statement.parse_simple_stmts = viaDescendL simpleStmtsBody := by
  funext src s pos x
  unfold statement.parse_simple_stmts viaDescendL simpleStmtsBody
  rfl

theorem simple_stmts_body_eq :
    simpleStmtsBody = orElseV statement.simple_stmts_single statement.simple_stmts_gathered := by
  funext src s pos x
  unfold simpleStmtsBody orElseV
  congr 1
  funext p
  obtain ⟨r, s1⟩ := p
  cases r with
  | Ok v =>
    cases v with
    | none => simp [core.result.Result.Insts.CoreOpsTry.branch]
    | some hit => simp [core.result.Result.Insts.CoreOpsTry.branch, parser.matched]
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch]

theorem simple_stmts_body : Spec.pythonGrammar.body .simple_stmts =
    .choice ([singlePeg] ++ [gatherPeg]) := rfl

theorem simple_stmts_not_leftRec : Spec.pythonGrammar.leftRec .simple_stmts = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem simple_stmts_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hS : RuleSpec toks src .simple_stmt statement.parse_simple_stmt x) :
    RawSpecL toks src .simple_stmts simpleStmtsBody x := by
  rw [simple_stmts_body_eq]
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altV toks src seeds .simple_stmts _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElseV_spec toks src seeds pos x _ _ _ _ _ 0 _ (cx_mono _ _ pos.val _)
      (simple_stmts_single_alt toks src seeds pos x _ (by scalar_tac) (SeedsFit.lower hfit (by decide))
        he hp hS)
      (last_specV toks src seeds pos x _ _ _ 1 _
        (simple_stmts_gathered_alt toks src seeds pos x _ (by scalar_tac)
          (SeedsFit.lower hfit (by decide)) he hr hp hS)))
  rw [chain_run _ _ .simple_stmts pos.val [singlePeg] gatherPeg (simple_stmts_not_leftRec)
    (simple_stmts_body) n]
  rfl

theorem parse_simple_stmts_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val → RuleSpec toks src .simple_stmt statement.parse_simple_stmt c) :
    ListSpec toks src .simple_stmts statement.parse_simple_stmts b := by
  rw [parse_simple_stmts_eq]
  exact desc_list_step toks src .simple_stmts simpleStmtsBody b
    (fun c hc => simple_stmts_raw_step toks src hr c (hS c hc))

end seedbed_python.parser
