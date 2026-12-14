import Proofs.Parser.PassStmt
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def breakBody : RuleFn := tokElse .KwBreak (finishProd (.Stmt .Break)) noMatchFn

theorem parse_break_stmt_eq : statement.parse_break_stmt = viaDescend breakBody := by
  funext src s pos x
  unfold statement.parse_break_stmt viaDescend breakBody tokElse noMatchFn finishProd
  rfl

theorem break_stmt_body (st : Spec.Stubs) : (Spec.grammar st).body .break_stmt =
    .choice ([] ++ [.seq [.tok .KwBreak]]) := rfl

theorem break_stmt_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .break_stmt = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem break_stmt_action (st : Spec.Stubs) (toks : List Spec.Tok) (p q k : Nat) :
    (Spec.grammar st).action src toks .break_stmt p q (.alt 0 (.seq [.tok k])) =
      .node (.breakStmt (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.breakStmtAction]

theorem break_means_prod (l : View) (id : tree.NodeId) (range : text.TextRange)
    (hid : id.val = l.nodes.length) :
    Means (l.push ⟨.Stmt .Break, range⟩) id (.breakStmt (specSpan range)) := by
  refine ⟨1, ?_⟩
  simp [meaning, View.push, hid]

theorem break_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize) : RawSpec st toks src .break_stmt breakBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold breakBody
  refine raw_of_alt st toks src seeds .break_stmt _ x pos s _ (fun n => ?_) hg hml hm hms
    (tok_else_spec st toks src seeds pos x .KwBreak (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      (by simp [Spec.isLayoutKind]) _ _ _ (fun _ => some .fail) _ 0 _ hr hp
      (fun nodes hit he' hk hm' => ?_) (finish_prod toks _ _ (fun l id range hid => break_means_prod l id range hid))
      (noMatch_alt st toks src seeds pos x _ _))
  · rw [chain_run st _ _ .break_stmt pos.val [] (.seq [.tok .KwBreak]) (break_stmt_not_leftRec st) (break_stmt_body st) n]
    rfl
  · refine ⟨.breakStmt (specSpan (toks.val[pos.val]).range), ?_, hm'⟩
    rw [he', break_stmt_action, extra_tok toks pos.val hp (by simp [hk, Spec.isLayoutKind])]

theorem parse_break_stmt_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks) : RuleSpec st toks src .break_stmt statement.parse_break_stmt b := by
  rw [parse_break_stmt_eq]
  exact desc_rule_step st toks src .break_stmt breakBody b (fun c _ => break_raw_step st toks src hr c)

def continueBody : RuleFn := tokElse .KwContinue (finishProd (.Stmt .Continue)) noMatchFn

theorem parse_continue_stmt_eq : statement.parse_continue_stmt = viaDescend continueBody := by
  funext src s pos x
  unfold statement.parse_continue_stmt viaDescend continueBody tokElse noMatchFn finishProd
  rfl

theorem continue_stmt_body (st : Spec.Stubs) : (Spec.grammar st).body .continue_stmt =
    .choice ([] ++ [.seq [.tok .KwContinue]]) := rfl

theorem continue_stmt_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .continue_stmt = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem continue_stmt_action (st : Spec.Stubs) (toks : List Spec.Tok) (p q k : Nat) :
    (Spec.grammar st).action src toks .continue_stmt p q (.alt 0 (.seq [.tok k])) =
      .node (.continueStmt (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.continueStmtAction]

theorem continue_means_prod (l : View) (id : tree.NodeId) (range : text.TextRange)
    (hid : id.val = l.nodes.length) :
    Means (l.push ⟨.Stmt .Continue, range⟩) id (.continueStmt (specSpan range)) := by
  refine ⟨1, ?_⟩
  simp [meaning, View.push, hid]

theorem continue_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize) : RawSpec st toks src .continue_stmt continueBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold continueBody
  refine raw_of_alt st toks src seeds .continue_stmt _ x pos s _ (fun n => ?_) hg hml hm hms
    (tok_else_spec st toks src seeds pos x .KwContinue (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      (by simp [Spec.isLayoutKind]) _ _ _ (fun _ => some .fail) _ 0 _ hr hp
      (fun nodes hit he' hk hm' => ?_) (finish_prod toks _ _ (fun l id range hid => continue_means_prod l id range hid))
      (noMatch_alt st toks src seeds pos x _ _))
  · rw [chain_run st _ _ .continue_stmt pos.val [] (.seq [.tok .KwContinue]) (continue_stmt_not_leftRec st) (continue_stmt_body st) n]
    rfl
  · refine ⟨.continueStmt (specSpan (toks.val[pos.val]).range), ?_, hm'⟩
    rw [he', continue_stmt_action, extra_tok toks pos.val hp (by simp [hk, Spec.isLayoutKind])]

theorem parse_continue_stmt_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks) : RuleSpec st toks src .continue_stmt statement.parse_continue_stmt b := by
  rw [parse_continue_stmt_eq]
  exact desc_rule_step st toks src .continue_stmt continueBody b (fun c _ => continue_raw_step st toks src hr c)

end seedbed_python.parser
