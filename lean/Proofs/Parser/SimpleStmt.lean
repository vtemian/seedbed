import Proofs.Parser.SimpleStmtGuards
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem kw_return (src : Slice U8) (s : Parser) (pos x : Usize) :
    statement.keyword_statement src s pos x .Return = guardFn .KwReturn statement.parse_return_stmt src s pos x := by
  unfold statement.keyword_statement statement.starts_keyword_statement guardFn
  rfl

theorem kw_import (src : Slice U8) (s : Parser) (pos x : Usize) :
    statement.keyword_statement src s pos x .Import = guardPFn importGuard statement.parse_import_stmt src s pos x := by
  unfold statement.keyword_statement guardPFn importGuard
  rfl

theorem kw_raise (src : Slice U8) (s : Parser) (pos x : Usize) :
    statement.keyword_statement src s pos x .Raise = guardFn .KwRaise statement.parse_raise_stmt src s pos x := by
  unfold statement.keyword_statement statement.starts_keyword_statement guardFn
  rfl

theorem kw_pass (src : Slice U8) (s : Parser) (pos x : Usize) :
    statement.keyword_statement src s pos x .Pass = guardFn .KwPass statement.parse_pass_stmt src s pos x := by
  unfold statement.keyword_statement statement.starts_keyword_statement guardFn
  rfl

theorem kw_del (src : Slice U8) (s : Parser) (pos x : Usize) :
    statement.keyword_statement src s pos x .Del = guardFn .KwDel statement.parse_del_stmt src s pos x := by
  unfold statement.keyword_statement statement.starts_keyword_statement guardFn
  rfl

theorem kw_yield (src : Slice U8) (s : Parser) (pos x : Usize) :
    statement.keyword_statement src s pos x .Yield = guardFn .KwYield statement.parse_yield_stmt src s pos x := by
  unfold statement.keyword_statement statement.starts_keyword_statement guardFn
  rfl

theorem kw_assert (src : Slice U8) (s : Parser) (pos x : Usize) :
    statement.keyword_statement src s pos x .Assert = guardFn .KwAssert statement.parse_assert_stmt src s pos x := by
  unfold statement.keyword_statement statement.starts_keyword_statement guardFn
  rfl

theorem kw_break (src : Slice U8) (s : Parser) (pos x : Usize) :
    statement.keyword_statement src s pos x .Break = guardFn .KwBreak statement.parse_break_stmt src s pos x := by
  unfold statement.keyword_statement statement.starts_keyword_statement guardFn
  rfl

theorem kw_continue (src : Slice U8) (s : Parser) (pos x : Usize) :
    statement.keyword_statement src s pos x .Continue =
      guardFn .KwContinue statement.parse_continue_stmt src s pos x := by
  unfold statement.keyword_statement statement.starts_keyword_statement guardFn
  rfl

theorem kw_global (src : Slice U8) (s : Parser) (pos x : Usize) :
    statement.keyword_statement src s pos x .Global = guardFn .KwGlobal statement.parse_global_stmt src s pos x := by
  unfold statement.keyword_statement statement.starts_keyword_statement guardFn
  rfl

theorem kw_nonlocal (src : Slice U8) (s : Parser) (pos x : Usize) :
    statement.keyword_statement src s pos x .Nonlocal =
      guardFn .KwNonlocal statement.parse_nonlocal_stmt src s pos x := by
  unfold statement.keyword_statement statement.starts_keyword_statement guardFn
  rfl

def guardedPeg (k : token.TokenKind) (N : Spec.Rule) : Spec.Peg Spec.Rule := .seq [.ahead (.tok k), .ref N]

def simpleHead : List (RuleFn × Spec.Peg Spec.Rule) :=
  [ (statement.parse_assignment, passAlt .assignment)
  , (guardPFn typeGuard statement.parse_type_alias,
      .seq [.ahead (.soft (Spec.Body.word "type")), .ref .type_alias])
  , (statement.expression_statement, passAlt .star_expressions)
  , (guardFn .KwReturn statement.parse_return_stmt, guardedPeg .KwReturn .return_stmt)
  , (guardPFn importGuard statement.parse_import_stmt,
      .seq [.ahead (.choice [.tok .KwImport, .tok .KwFrom]), .ref .import_stmt])
  , (guardFn .KwRaise statement.parse_raise_stmt, guardedPeg .KwRaise .raise_stmt)
  , (guardFn .KwPass statement.parse_pass_stmt, guardedPeg .KwPass .pass_stmt)
  , (guardFn .KwDel statement.parse_del_stmt, guardedPeg .KwDel .del_stmt)
  , (guardFn .KwYield statement.parse_yield_stmt, guardedPeg .KwYield .yield_stmt)
  , (guardFn .KwAssert statement.parse_assert_stmt, guardedPeg .KwAssert .assert_stmt)
  , (guardFn .KwBreak statement.parse_break_stmt, guardedPeg .KwBreak .break_stmt)
  , (guardFn .KwContinue statement.parse_continue_stmt, guardedPeg .KwContinue .continue_stmt)
  , (guardFn .KwGlobal statement.parse_global_stmt, guardedPeg .KwGlobal .global_stmt) ]

def simpleLast : RuleFn × Spec.Peg Spec.Rule :=
  (guardFn .KwNonlocal statement.parse_nonlocal_stmt, guardedPeg .KwNonlocal .nonlocal_stmt)

theorem simple_stmt_raw_eq : statement.simple_stmt_raw = altChain simpleHead simpleLast := by
  funext src s pos x
  unfold statement.simple_stmt_raw statement.keyword_statements
  simp only [kw_return, kw_import, kw_raise, kw_pass, kw_del, kw_yield, kw_assert, kw_break, kw_continue,
    kw_global, kw_nonlocal, type_alias_eq]
  rfl

theorem parse_simple_stmt_eq : statement.parse_simple_stmt = viaDescend (memoBody .SimpleStmt) := by
  funext src s pos x
  unfold statement.parse_simple_stmt viaDescend memoBody
  rfl

theorem simple_stmt_dispatch_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .SimpleStmt = statement.simple_stmt_raw src s pos x := by
  unfold memo_dispatch
  rfl

theorem simple_stmt_body (st : Spec.Stubs) : (Spec.grammar st).body .simple_stmt =
    .choice (simpleHead.map Prod.snd ++ [simpleLast.2]) := rfl

theorem simple_stmt_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .simple_stmt = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem simple_stmt_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hA : RuleSpec st toks src .assignment statement.parse_assignment x)
    (hT : RuleSpec st toks src .type_alias statement.parse_type_alias x)
    (hS : RuleSpec st toks src .star_expressions expression.parse_star_expressions x)
    (hRet : RuleSpec st toks src .return_stmt statement.parse_return_stmt x)
    (hImp : RuleSpec st toks src .import_stmt statement.parse_import_stmt x)
    (hRai : RuleSpec st toks src .raise_stmt statement.parse_raise_stmt x)
    (hPas : RuleSpec st toks src .pass_stmt statement.parse_pass_stmt x)
    (hDel : RuleSpec st toks src .del_stmt statement.parse_del_stmt x)
    (hYie : RuleSpec st toks src .yield_stmt statement.parse_yield_stmt x)
    (hAss : RuleSpec st toks src .assert_stmt statement.parse_assert_stmt x)
    (hBre : RuleSpec st toks src .break_stmt statement.parse_break_stmt x)
    (hCon : RuleSpec st toks src .continue_stmt statement.parse_continue_stmt x)
    (hGlo : RuleSpec st toks src .global_stmt statement.parse_global_stmt x)
    (hNon : RuleSpec st toks src .nonlocal_stmt statement.parse_nonlocal_stmt x) :
    RawSpec st toks src .simple_stmt statement.simple_stmt_raw x := by
  intro seeds s pos he hfit hg hp hml hm hms
  rw [simple_stmt_raw_eq]
  have hf : ((x.val + 1) / 2 - 1) ≤ x.val / 2 := by scalar_tac
  have hl : ∀ N, rank N < rank .simple_stmt → SeedsFit N seeds pos.val :=
    fun N hN => SeedsFit.lower hfit hN
  have ha := simple_stmt_actions (src := specSrc src) st (specToks toks) pos.val
  refine raw_of_alt st toks src seeds .simple_stmt _ x pos s _ (fun n => ?_) hg hml hm hms
    (altChain_spec st toks src seeds pos x _ (ActQ st (specSrc src) (specToks toks) .simple_stmt pos.val) simpleLast
      simpleHead 0 ?_ ?_)
  · rw [chain_run st _ _ .simple_stmt pos.val (simpleHead.map Prod.snd) simpleLast.2
      (simple_stmt_not_leftRec st) (simple_stmt_body st) n]
    rfl
  · refine ⟨pass_alt st toks src seeds .simple_stmt .assignment 0 _ pos x _
      (fun q v => (ha q).2.1 0 v (by decide)) (hl .assignment (by simp [rank])) he hp hf hA, ?_⟩
    refine ⟨guarded_pred_alt st toks src seeds .simple_stmt .type_alias 1 _ typeGuard
      (.soft (Spec.Body.word "type")) pos x _ (fun s' hg' => type_guard_spec st toks src pos s' hg')
      (fun q v => (ha q).2.2 1 v (by decide)) (hl .type_alias (by simp [rank])) he hp hf hT, ?_⟩
    refine ⟨expr_alt st toks src seeds pos x _ hf (hl .star_expressions (by simp [rank])) he hr hp hS, ?_⟩
    refine ⟨guarded_tok_alt st toks src seeds .simple_stmt .return_stmt 3 _ .KwReturn pos x _ (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      (fun q v => (ha q).2.2 3 v (by decide)) (hl .return_stmt (by simp [rank])) he hp hf hRet, ?_⟩
    refine ⟨guarded_pred_alt st toks src seeds .simple_stmt .import_stmt 4 _ importGuard
      (.choice [.tok .KwImport, .tok .KwFrom]) pos x _ (fun s' hg' => import_guard_spec st toks src pos s' hg')
      (fun q v => (ha q).2.2 4 v (by decide)) (hl .import_stmt (by simp [rank])) he hp hf hImp, ?_⟩
    refine ⟨guarded_tok_alt st toks src seeds .simple_stmt .raise_stmt 5 _ .KwRaise pos x _ (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      (fun q v => (ha q).2.2 5 v (by decide)) (hl .raise_stmt (by simp [rank])) he hp hf hRai, ?_⟩
    refine ⟨guarded_tok_alt st toks src seeds .simple_stmt .pass_stmt 6 _ .KwPass pos x _ (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      (fun q v => (ha q).2.2 6 v (by decide)) (hl .pass_stmt (by simp [rank])) he hp hf hPas, ?_⟩
    refine ⟨guarded_tok_alt st toks src seeds .simple_stmt .del_stmt 7 _ .KwDel pos x _ (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      (fun q v => (ha q).2.2 7 v (by decide)) (hl .del_stmt (by simp [rank])) he hp hf hDel, ?_⟩
    refine ⟨guarded_tok_alt st toks src seeds .simple_stmt .yield_stmt 8 _ .KwYield pos x _ (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      (fun q v => (ha q).2.2 8 v (by decide)) (hl .yield_stmt (by simp [rank])) he hp hf hYie, ?_⟩
    refine ⟨guarded_tok_alt st toks src seeds .simple_stmt .assert_stmt 9 _ .KwAssert pos x _ (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      (fun q v => (ha q).2.2 9 v (by decide)) (hl .assert_stmt (by simp [rank])) he hp hf hAss, ?_⟩
    refine ⟨guarded_tok_alt st toks src seeds .simple_stmt .break_stmt 10 _ .KwBreak pos x _ (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      (fun q v => (ha q).2.2 10 v (by decide)) (hl .break_stmt (by simp [rank])) he hp hf hBre, ?_⟩
    refine ⟨guarded_tok_alt st toks src seeds .simple_stmt .continue_stmt 11 _ .KwContinue pos x _ (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      (fun q v => (ha q).2.2 11 v (by decide)) (hl .continue_stmt (by simp [rank])) he hp hf hCon, ?_⟩
    exact ⟨guarded_tok_alt st toks src seeds .simple_stmt .global_stmt 12 _ .KwGlobal pos x _ (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      (fun q v => (ha q).2.2 12 v (by decide)) (hl .global_stmt (by simp [rank])) he hp hf hGlo, trivial⟩
  · exact guarded_tok_alt st toks src seeds .simple_stmt .nonlocal_stmt 13 _ .KwNonlocal pos x _ (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      (fun q v => (ha q).2.2 13 v (by decide)) (hl .nonlocal_stmt (by simp [rank])) he hp hf hNon

theorem parse_simple_stmt_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hA : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .assignment statement.parse_assignment c)
    (hT : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .type_alias statement.parse_type_alias c)
    (hS : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .star_expressions expression.parse_star_expressions c)
    (hRet : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .return_stmt statement.parse_return_stmt c)
    (hImp : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .import_stmt statement.parse_import_stmt c)
    (hRai : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .raise_stmt statement.parse_raise_stmt c)
    (hPas : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .pass_stmt statement.parse_pass_stmt c)
    (hDel : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .del_stmt statement.parse_del_stmt c)
    (hYie : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .yield_stmt statement.parse_yield_stmt c)
    (hAss : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .assert_stmt statement.parse_assert_stmt c)
    (hBre : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .break_stmt statement.parse_break_stmt c)
    (hCon : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .continue_stmt statement.parse_continue_stmt c)
    (hGlo : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .global_stmt statement.parse_global_stmt c)
    (hNon : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .nonlocal_stmt statement.parse_nonlocal_stmt c) :
    RuleSpec st toks src .simple_stmt statement.parse_simple_stmt b := by
  rw [parse_simple_stmt_eq]
  exact memo_rule_step st toks src .SimpleStmt statement.simple_stmt_raw simple_stmt_dispatch_eq b
    (fun c hc => simple_stmt_raw_step st toks src hr c (hA c hc) (hT c hc) (hS c hc) (hRet c hc) (hImp c hc)
      (hRai c hc) (hPas c hc) (hDel c hc) (hYie c hc) (hAss c hc) (hBre c hc) (hCon c hc) (hGlo c hc)
      (hNon c hc))

end seedbed_python.parser
