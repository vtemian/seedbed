import Proofs.Parser.GlobalStmtAlt
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem global_stmt_body : Spec.pythonGrammar.body .global_stmt =
    .choice ([] ++ [namesAlt .KwGlobal]) := rfl

theorem nonlocal_stmt_body : Spec.pythonGrammar.body .nonlocal_stmt =
    .choice ([] ++ [namesAlt .KwNonlocal]) := rfl

theorem global_stmt_not_leftRec : Spec.pythonGrammar.leftRec .global_stmt = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem nonlocal_stmt_not_leftRec : Spec.pythonGrammar.leftRec .nonlocal_stmt = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem global_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize) :
    RawSpec toks src .global_stmt (namesBody .KwGlobal (fun l => .Stmt (.Global l))) x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt toks src seeds .global_stmt _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec toks src seeds pos x _ _ _ 0 _
      (names_alt toks src seeds .global_stmt .KwGlobal (fun l => .Stmt (.Global l)) Spec.Node.globalStmt
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
        (fun p q t items => by
          simp [grammar_action, Spec.spineAction, Spec.globalStmtAction])
        (fun l id nl range L hid hs => global_means l id nl range L hid hs) pos x _ hr))
  rw [chain_run _ _ .global_stmt pos.val [] (namesAlt .KwGlobal)
    (global_stmt_not_leftRec) (global_stmt_body) n]
  rfl

theorem nonlocal_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize) :
    RawSpec toks src .nonlocal_stmt (namesBody .KwNonlocal (fun l => .Stmt (.Nonlocal l))) x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt toks src seeds .nonlocal_stmt _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec toks src seeds pos x _ _ _ 0 _
      (names_alt toks src seeds .nonlocal_stmt .KwNonlocal (fun l => .Stmt (.Nonlocal l))
        Spec.Node.nonlocalStmt
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
        (fun p q t items => by
          simp [grammar_action, Spec.spineAction, Spec.nonlocalStmtAction])
        (fun l id nl range L hid hs => nonlocal_means l id nl range L hid hs) pos x _ hr))
  rw [chain_run _ _ .nonlocal_stmt pos.val [] (namesAlt .KwNonlocal)
    (nonlocal_stmt_not_leftRec) (nonlocal_stmt_body) n]
  rfl

theorem parse_global_stmt_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks) :
    RuleSpec toks src .global_stmt statement.parse_global_stmt b := by
  rw [parse_global_stmt_eq]
  exact desc_rule_step toks src .global_stmt _ b (fun c _ => global_raw_step toks src hr c)

theorem parse_nonlocal_stmt_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks) :
    RuleSpec toks src .nonlocal_stmt statement.parse_nonlocal_stmt b := by
  rw [parse_nonlocal_stmt_eq]
  exact desc_rule_step toks src .nonlocal_stmt _ b (fun c _ => nonlocal_raw_step toks src hr c)

end seedbed_python.parser
