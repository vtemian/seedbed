import Spec.TypeScript.Full.ControlRun

namespace Spec.TypeScript.Full

open Initial

def clauseNode (ctx : Context) (start : Nat) (test : Option Node) (items : Items Node) : Node :=
  match test with
  | none => .inContext ctx ⟨start, items.span.stop⟩ .defaultClause (.many items .nil)
  | some v => .inContext ctx ⟨start, items.span.stop⟩ .caseClause (.child v (.many items .nil))

def clauseList (src : Source) (ctx : Context) (call : Call Value) (start : Nat)
    (test : Option Node) (pos : Nat) : Reply Node :=
  bindReply (call .statement_list ctx pos) fun items q =>
    bindReply (controlCheck src ctx q clauseEnd) fun _ p =>
      .hit (clauseNode ctx start test items) p {}

def clauseColon (src : Source) (ctx : Context) (call : Call Value) (start : Nat)
    (test : Option Node) (pos : Nat) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .colon) fun _ p => clauseList src ctx call start test p

def clauseTest (src : Source) (ctx : Context) (call : Call Value) (start pos : Nat) : Reply Node :=
  bindReply (statementRead src ctx pos call) fun v p => clauseColon src ctx call start (some v) p

def switchNode (ctx : Context) (start : Nat) (test body : Node) : Node :=
  .inContext ctx ⟨start, body.span.stop⟩ .switchStatement
    (.child test (.child body (.flag false .nil)))

def switchBody (src : Source) (ctx : Context) (call : Call Value) (start : Nat) (test : Node)
    (pos : Nat) : Reply Node :=
  bindReply (controlBrace src ctx pos) fun _ q =>
    bindReply (call .case_block ctx q) fun body p => .hit (switchNode ctx start test body) p {}

def switchClose (src : Source) (ctx : Context) (call : Call Value) (start : Nat) (test : Node)
    (pos : Nat) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .rightParen) fun _ q =>
    switchBody src ctx call start test q

def switchTest (src : Source) (ctx : Context) (call : Call Value) (start pos : Nat) : Reply Node :=
  bindReply (statementRead src ctx pos call) (switchClose src ctx call start)

def switchOpen (src : Source) (ctx : Context) (call : Call Value) (start pos : Nat) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .leftParen) fun _ q => switchTest src ctx call start q

variable {src : Source} {call : Call Value} {ctx : Context} {pos start : Nat}
  {extra : Rule → Bool} {r : Rule}

theorem eval_clauseStatements :
    eval (owner := r) src call ctx pos clauseStatements =
      bindReply (call .statement_list ctx pos) fun items q =>
        bindReply (controlCheck src ctx q clauseEnd) fun _ p => .hit items p {} := by
  simp only [clauseStatements, eval_map, eval_seq, eval_ref, bindReply_assoc, bindReply_pure]
  congr 1
  funext items q
  exact control_checked clauseEnd (fun p => .hit items p {})

theorem run_incremental_case_clause (d : Nat) (on : extra .case_clause = true) :
    run (incremental extra) src (d + 1) .case_clause ctx pos =
      markReply .case_clause "case" pos (bindReply (importWord src ctx pos .kwCase)
        fun kw p => clauseTest src ctx (run (incremental extra) src d) kw.span.start p) := by
  rw [run, incremental_step (body := caseClause) on rfl]
  change eval src (run (incremental extra) src d) ctx pos caseClause = _
  rw [caseClause, eval_tag, ite_eq_left (by rfl)]
  simp only [eval_importMap, eval_seq, eval_importWord (by decide : TokenKind.kwCase ≠ .eof),
    eval_statementOperand, eval_importRequired (by decide : TokenKind.colon ≠ .eof),
    eval_clauseStatements, bindReply_assoc, bindReply_pure]
  rfl

theorem run_incremental_default_clause (d : Nat) (on : extra .default_clause = true) :
    run (incremental extra) src (d + 1) .default_clause ctx pos =
      markReply .default_clause "default" pos (bindReply (importWord src ctx pos .kwDefault)
        fun kw p => clauseColon src ctx (run (incremental extra) src d) kw.span.start none p) := by
  rw [run, incremental_step (body := defaultClause) on rfl]
  change eval src (run (incremental extra) src d) ctx pos defaultClause = _
  rw [defaultClause, eval_tag, ite_eq_left (by rfl)]
  simp only [eval_importMap, eval_seq, eval_importWord (by decide : TokenKind.kwDefault ≠ .eof),
    eval_importRequired (by decide : TokenKind.colon ≠ .eof), eval_clauseStatements,
    bindReply_assoc, bindReply_pure]
  rfl

theorem run_incremental_switch_statement (d : Nat) (on : extra .switch_statement = true) :
    run (incremental extra) src (d + 1) .switch_statement ctx pos =
      markReply .switch_statement "switch" pos (bindReply (importWord src ctx pos .kwSwitch)
        fun kw p => switchOpen src ctx (run (incremental extra) src d) kw.span.start p) := by
  rw [run, incremental_step (body := switchStatement) on rfl]
  change eval src (run (incremental extra) src d) ctx pos switchStatement = _
  rw [switchStatement, eval_tag, ite_eq_left (by rfl)]
  simp only [eval_importMap, eval_seq, eval_ref, eval_statementCondition, conditionReply,
    eval_importWord (by decide : TokenKind.kwSwitch ≠ .eof), signatureDelimiter,
    bindReply_assoc, bindReply_pure, control_checked (· == .leftBrace)]
  rfl

end Spec.TypeScript.Full
