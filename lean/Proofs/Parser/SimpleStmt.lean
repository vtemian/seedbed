import Proofs.Parser.ExprStart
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

def skipIf (skip : Bool) (g : RuleFn) : RuleFn :=
  if skip then fun _ s _ _ => ok (.Ok none, s) else g

theorem orElse_skip (f g : RuleFn) : orElse (skipIf true f) g = g := by
  funext src s pos x
  simp [orElse, skipIf, core.result.Result.Insts.CoreOpsTry.branch]

theorem skipIf_alt (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (skip : Bool) (hskip : skip = true → ExprStart.Blocked (specToks toks) pos.val)
    {g : RuleFn} {e : Spec.Peg Spec.Rule} {f : Nat} {Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (hm : ExprStart.Blocked (specToks toks) pos.val →
      Eventually (fun n => cx (specSrc src) (specToks toks) pos.val n e) .fail)
    (h : AltSpec toks src seeds pos g x (fun n => cx (specSrc src) (specToks toks) pos.val n e) f Q) :
    AltSpec toks src seeds pos (skipIf skip g) x (fun n => cx (specSrc src) (specToks toks) pos.val n e) f Q := by
  cases skip with
  | false => exact h
  | true =>
    intro s hg hml hmemo hms
    simp only [skipIf, ↓reduceIte, WP.spec_ok]
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hmemo, hms⟩, hm (hskip rfl)⟩

theorem skip_pass (src : List Nat) (toks : List Spec.Tok) (p : Nat) (r : Spec.Rule)
    (hr : ExprStart.IsExpression r = true) (hk : ExprStart.Blocked toks p) :
    Eventually (fun n => cx src toks p n (passAlt r)) .fail := by
  refine ⟨rank r + 1, fun n hn => ?_⟩
  dsimp only
  rw [passX, ExprStart.run_fail src toks p hk n [] (by intro a ha; contradiction) r hr hn]
  rfl

theorem skip_type (src : List Nat) (toks : List Spec.Tok) (p : Nat) (hk : ExprStart.Blocked toks p) :
    Eventually (fun n => cx src toks p n (.seq [.ahead (.soft (Spec.Body.word "type")), .ref .type_alias])) .fail := by
  obtain ⟨k, hk, hb⟩ := hk
  have hn : k ≠ .Name := fun h => by subst h; contradiction
  have hsoft : Spec.softAt src toks p (Spec.Body.word "type") = false := by
    unfold Spec.kindAt at hk
    unfold Spec.softAt
    cases he : toks[p]? with
    | none => simp [he] at hk
    | some t =>
      simp [he] at hk
      simp [hk, hn]
  refine ⟨0, fun n _ => ?_⟩
  apply ahead_false
  simp [cx, Spec.exec, hsoft, Spec.aheadRes]

def simpleHead (skip : Bool) : List (RuleFn × Spec.Peg Spec.Rule) :=
  [ (skipIf skip statement.parse_assignment, passAlt .assignment)
  , (skipIf skip (guardPFn typeGuard statement.parse_type_alias),
      .seq [.ahead (.soft (Spec.Body.word "type")), .ref .type_alias])
  , (skipIf skip statement.expression_statement, passAlt .star_expressions)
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

theorem simple_stmt_raw_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    statement.simple_stmt_raw src s pos x = (do
      let skip ← cannot_start_expression s pos x
      altChain (simpleHead skip) simpleLast src s pos x) := by
  unfold statement.simple_stmt_raw statement.keyword_statements
  simp only [kw_return, kw_import, kw_raise, kw_pass, kw_del, kw_yield, kw_assert, kw_break, kw_continue,
    kw_global, kw_nonlocal, type_alias_eq]
  congr 1
  funext skip
  cases skip
  · rfl
  · simp only [↓reduceIte, simpleHead, altChain, orElse_skip]
    rfl

def simpleStmtBody : RuleFn := fun src s pos x =>
  if x > 32#usize then statement.simple_stmt_raw src s pos x
  else memoBody .SimpleStmt src s pos x

theorem parse_simple_stmt_eq : statement.parse_simple_stmt = viaDescend simpleStmtBody := by
  funext src s pos x
  unfold statement.parse_simple_stmt viaDescend simpleStmtBody memoBody
  rfl

theorem simple_stmt_dispatch_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .SimpleStmt = statement.simple_stmt_raw src s pos x := by
  unfold memo_dispatch
  rfl

theorem simple_stmt_body (skip : Bool) : Spec.pythonGrammar.body .simple_stmt =
    .choice ((simpleHead skip).map Prod.snd ++ [simpleLast.2]) := rfl

theorem simple_stmt_not_leftRec : Spec.pythonGrammar.leftRec .simple_stmt = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem simple_stmt_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hA : RuleSpec toks src .assignment statement.parse_assignment x)
    (hT : RuleSpec toks src .type_alias statement.parse_type_alias x)
    (hS : RuleSpec toks src .star_expressions expression.parse_star_expressions x)
    (hRet : RuleSpec toks src .return_stmt statement.parse_return_stmt x)
    (hImp : RuleSpec toks src .import_stmt statement.parse_import_stmt x)
    (hRai : RuleSpec toks src .raise_stmt statement.parse_raise_stmt x)
    (hPas : RuleSpec toks src .pass_stmt statement.parse_pass_stmt x)
    (hDel : RuleSpec toks src .del_stmt statement.parse_del_stmt x)
    (hYie : RuleSpec toks src .yield_stmt statement.parse_yield_stmt x)
    (hAss : RuleSpec toks src .assert_stmt statement.parse_assert_stmt x)
    (hBre : RuleSpec toks src .break_stmt statement.parse_break_stmt x)
    (hCon : RuleSpec toks src .continue_stmt statement.parse_continue_stmt x)
    (hGlo : RuleSpec toks src .global_stmt statement.parse_global_stmt x)
    (hNon : RuleSpec toks src .nonlocal_stmt statement.parse_nonlocal_stmt x) :
    RawSpec toks src .simple_stmt statement.simple_stmt_raw x := by
  intro seeds s pos he hfit hg hp hml hm hms
  rw [simple_stmt_raw_eq]
  step with cannot_start_expression_spec s pos x as ⟨skip, hskip⟩
  rw [hg.1] at hskip
  have hf : ((x.val + 1) / 2 - 1) ≤ x.val / 2 := by scalar_tac
  have hl : ∀ N, rank N < rank .simple_stmt → SeedsFit N seeds pos.val :=
    fun N hN => SeedsFit.lower hfit hN
  have ha := simple_stmt_actions (src := specSrc src) (specToks toks) pos.val
  refine raw_of_alt toks src seeds .simple_stmt _ x pos s _ (fun n => ?_) hg hml hm hms
    (altChain_spec toks src seeds pos x _ (ActQ (specSrc src) (specToks toks) .simple_stmt pos.val) simpleLast
      (simpleHead skip) 0 ?_ ?_)
  · rw [chain_run _ _ .simple_stmt pos.val ((simpleHead skip).map Prod.snd) simpleLast.2
      (simple_stmt_not_leftRec) (simple_stmt_body skip) n]
    rfl
  · refine ⟨skipIf_alt toks src seeds pos x skip hskip (skip_pass _ _ _ .assignment rfl)
      (pass_alt toks src seeds .simple_stmt .assignment 0 _ pos x _
      (fun q v => (ha q).2.1 0 v (by decide)) (hl .assignment (by decide)) he hp hf hA), ?_⟩
    refine ⟨skipIf_alt toks src seeds pos x skip hskip (skip_type _ _ _)
      (guarded_pred_alt toks src seeds .simple_stmt .type_alias 1 _ typeGuard
      (.soft (Spec.Body.word "type")) pos x _ (fun s' hg' => type_guard_spec toks src pos s' hg')
      (fun q v => (ha q).2.2 1 v (by decide)) (hl .type_alias (by decide)) he hp hf hT), ?_⟩
    refine ⟨skipIf_alt toks src seeds pos x skip hskip (skip_pass _ _ _ .star_expressions rfl)
      (expr_alt toks src seeds pos x _ hf (hl .star_expressions (by decide)) he hr hp hS), ?_⟩
    refine ⟨guarded_tok_alt toks src seeds .simple_stmt .return_stmt 3 _ .KwReturn pos x _ (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      (fun q v => (ha q).2.2 3 v (by decide)) (hl .return_stmt (by decide)) he hp hf hRet, ?_⟩
    refine ⟨guarded_pred_alt toks src seeds .simple_stmt .import_stmt 4 _ importGuard
      (.choice [.tok .KwImport, .tok .KwFrom]) pos x _ (fun s' hg' => import_guard_spec toks src pos s' hg')
      (fun q v => (ha q).2.2 4 v (by decide)) (hl .import_stmt (by decide)) he hp hf hImp, ?_⟩
    refine ⟨guarded_tok_alt toks src seeds .simple_stmt .raise_stmt 5 _ .KwRaise pos x _ (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      (fun q v => (ha q).2.2 5 v (by decide)) (hl .raise_stmt (by decide)) he hp hf hRai, ?_⟩
    refine ⟨guarded_tok_alt toks src seeds .simple_stmt .pass_stmt 6 _ .KwPass pos x _ (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      (fun q v => (ha q).2.2 6 v (by decide)) (hl .pass_stmt (by decide)) he hp hf hPas, ?_⟩
    refine ⟨guarded_tok_alt toks src seeds .simple_stmt .del_stmt 7 _ .KwDel pos x _ (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      (fun q v => (ha q).2.2 7 v (by decide)) (hl .del_stmt (by decide)) he hp hf hDel, ?_⟩
    refine ⟨guarded_tok_alt toks src seeds .simple_stmt .yield_stmt 8 _ .KwYield pos x _ (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      (fun q v => (ha q).2.2 8 v (by decide)) (hl .yield_stmt (by decide)) he hp hf hYie, ?_⟩
    refine ⟨guarded_tok_alt toks src seeds .simple_stmt .assert_stmt 9 _ .KwAssert pos x _ (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      (fun q v => (ha q).2.2 9 v (by decide)) (hl .assert_stmt (by decide)) he hp hf hAss, ?_⟩
    refine ⟨guarded_tok_alt toks src seeds .simple_stmt .break_stmt 10 _ .KwBreak pos x _ (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      (fun q v => (ha q).2.2 10 v (by decide)) (hl .break_stmt (by decide)) he hp hf hBre, ?_⟩
    refine ⟨guarded_tok_alt toks src seeds .simple_stmt .continue_stmt 11 _ .KwContinue pos x _ (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      (fun q v => (ha q).2.2 11 v (by decide)) (hl .continue_stmt (by decide)) he hp hf hCon, ?_⟩
    exact ⟨guarded_tok_alt toks src seeds .simple_stmt .global_stmt 12 _ .KwGlobal pos x _ (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      (fun q v => (ha q).2.2 12 v (by decide)) (hl .global_stmt (by decide)) he hp hf hGlo, trivial⟩
  · exact guarded_tok_alt toks src seeds .simple_stmt .nonlocal_stmt 13 _ .KwNonlocal pos x _ (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      (fun q v => (ha q).2.2 13 v (by decide)) (hl .nonlocal_stmt (by decide)) he hp hf hNon

theorem parse_simple_stmt_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hA : ∀ c, c.val + 1 = b.val → RuleSpec toks src .assignment statement.parse_assignment c)
    (hT : ∀ c, c.val + 1 = b.val → RuleSpec toks src .type_alias statement.parse_type_alias c)
    (hS : ∀ c, c.val + 1 = b.val → RuleSpec toks src .star_expressions expression.parse_star_expressions c)
    (hRet : ∀ c, c.val + 1 = b.val → RuleSpec toks src .return_stmt statement.parse_return_stmt c)
    (hImp : ∀ c, c.val + 1 = b.val → RuleSpec toks src .import_stmt statement.parse_import_stmt c)
    (hRai : ∀ c, c.val + 1 = b.val → RuleSpec toks src .raise_stmt statement.parse_raise_stmt c)
    (hPas : ∀ c, c.val + 1 = b.val → RuleSpec toks src .pass_stmt statement.parse_pass_stmt c)
    (hDel : ∀ c, c.val + 1 = b.val → RuleSpec toks src .del_stmt statement.parse_del_stmt c)
    (hYie : ∀ c, c.val + 1 = b.val → RuleSpec toks src .yield_stmt statement.parse_yield_stmt c)
    (hAss : ∀ c, c.val + 1 = b.val → RuleSpec toks src .assert_stmt statement.parse_assert_stmt c)
    (hBre : ∀ c, c.val + 1 = b.val → RuleSpec toks src .break_stmt statement.parse_break_stmt c)
    (hCon : ∀ c, c.val + 1 = b.val → RuleSpec toks src .continue_stmt statement.parse_continue_stmt c)
    (hGlo : ∀ c, c.val + 1 = b.val → RuleSpec toks src .global_stmt statement.parse_global_stmt c)
    (hNon : ∀ c, c.val + 1 = b.val → RuleSpec toks src .nonlocal_stmt statement.parse_nonlocal_stmt c) :
    RuleSpec toks src .simple_stmt statement.parse_simple_stmt b := by
  rw [parse_simple_stmt_eq]
  refine desc_rule_step toks src .simple_stmt simpleStmtBody b ?_
  intro c hc
  have raw := simple_stmt_raw_step toks src hr c (hA c hc) (hT c hc) (hS c hc) (hRet c hc) (hImp c hc)
    (hRai c hc) (hPas c hc) (hDel c hc) (hYie c hc) (hAss c hc) (hBre c hc) (hCon c hc) (hGlo c hc)
    (hNon c hc)
  have memo := memoized_spec toks src .SimpleStmt statement.simple_stmt_raw simple_stmt_dispatch_eq c raw
  intro seeds s pos he hfit hg hp hml hm hms
  unfold simpleStmtBody
  split
  · exact raw seeds s pos he hfit hg hp hml hm hms
  · exact memo seeds s pos he hfit hg hp hml hm hms

end seedbed_python.parser
