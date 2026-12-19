import Proofs.Parser.CachedArgument
import Proofs.Parser.SimpleStmts3
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem simple_stmts_body_eq (src : Slice U8) (s : Parser) (pos x : Usize)
    (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError) (s1 : Parser)
    (h : statement.parse_simple_stmt src s pos x = ok (r, s1)) :
    simpleStmtsBody src s pos x = orElseV simpleStmtsSingle simpleStmtsGathered src s pos x := by
  unfold simpleStmtsBody orElseV simpleStmtsSingle simpleStmtsGathered
  rcases r with (_ | first) | e
  · simp [h, core.result.Result.Insts.CoreOpsTry.branch, no_match]
  · simp [h, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc]
    congr 1
    funext newline
    cases newline <;> simp [h, no_match,
      matched, oneVec_eq, Std.bind_assoc]
  · simp [h, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem simple_stmts_body : Spec.pythonGrammar.body .simple_stmts =
    .choice ([singlePeg] ++ [gatherPeg]) := rfl

theorem simple_stmts_not_leftRec : Spec.pythonGrammar.leftRec .simple_stmts = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem simple_stmts_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hS : RuleSpec toks src .simple_stmt statement.parse_simple_stmt x) :
    RawSpecL toks src .simple_stmts simpleStmtsBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  obtain ⟨⟨r, s1⟩, h, _⟩ := result_witness
    (hS seeds s pos he (SeedsFit.lower hfit (by decide)) hg hp hml hm hms)
  rw [simple_stmts_body_eq src s pos x r s1 h]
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
