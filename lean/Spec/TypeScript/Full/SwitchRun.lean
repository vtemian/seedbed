import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ControlRun

namespace Spec.TypeScript.Full

open Initial

def clauseNode (ctx : Context) (start : Nat) (test : Option Node) (items : Items Node) : Node :=
  match test with
  | none => .inContext ctx ⟨start, items.span.stop⟩ .defaultClause (.many items .nil)
  | some v => .inContext ctx ⟨start, items.span.stop⟩ .caseClause (.child v (.many items .nil))

def clauseList (src : Read.Input) (ctx : Context) (call : Call Value) (start : Nat)
    (test : Option Node) (pos : Nat) : Reply Node :=
  bindReply (call .statement_list ctx pos) fun items q =>
    bindReply (controlCheck src ctx q clauseEnd) fun _ p =>
      .hit (clauseNode ctx start test items) p {}

def clauseColon (src : Read.Input) (ctx : Context) (call : Call Value) (start : Nat)
    (test : Option Node) (pos : Nat) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .colon) fun _ p => clauseList src ctx call start test p

def clauseTest (src : Read.Input) (ctx : Context) (call : Call Value) (start pos : Nat) : Reply Node :=
  bindReply (statementRead src ctx pos call) fun v p => clauseColon src ctx call start (some v) p

def switchNode (ctx : Context) (start : Nat) (test body : Node) : Node :=
  .inContext ctx ⟨start, body.span.stop⟩ .switchStatement
    (.child test (.child body (.flag false .nil)))

def switchBody (src : Read.Input) (ctx : Context) (call : Call Value) (start : Nat) (test : Node)
    (pos : Nat) : Reply Node :=
  bindReply (controlBrace src ctx pos) fun _ q =>
    bindReply (call .case_block ctx q) fun body p => .hit (switchNode ctx start test body) p {}

def switchClose (src : Read.Input) (ctx : Context) (call : Call Value) (start : Nat) (test : Node)
    (pos : Nat) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .rightParen) fun _ q =>
    switchBody src ctx call start test q

def switchTest (src : Read.Input) (ctx : Context) (call : Call Value) (start pos : Nat) : Reply Node :=
  bindReply (statementRead src ctx pos call) (switchClose src ctx call start)

def switchOpen (src : Read.Input) (ctx : Context) (call : Call Value) (start pos : Nat) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .leftParen) fun _ q => switchTest src ctx call start q

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos start : Nat}
  {extra : Rule → Bool} {r : Rule}

theorem eval_clauseStatements :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos clauseStatements =
      bindReply (call .statement_list ctx pos) fun items q =>
        bindReply (controlCheck src ctx q clauseEnd) fun _ p => .hit items p {} := by
  simp only [clauseStatements, Doc.eval_map, Doc.eval_seq, Doc.eval_ref, bindReply_assoc, bindReply_pure]
  congr 1
  funext items q
  exact control_checked clauseEnd (fun p => .hit items p {})

theorem run_incremental_case_clause (d : Nat) (on : extra .case_clause = true) :
    Read.run (incremental extra) src (d + 1) .case_clause ctx pos =
      markReply .case_clause "case" pos (bindReply (importWord src ctx pos .kwCase)
        fun kw p => clauseTest src ctx (Read.run (incremental extra) src d) kw.span.start p) := by
  rw [Read.incremental_step (body := caseClause) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos caseClause = _
  rw [caseClause, Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [Doc.eval_importMap, Doc.eval_seq, eval_importWord (src := src) (by decide : TokenKind.kwCase ≠ .eof),
    eval_statementOperand (src := src), eval_importRequired (src := src) (by decide : TokenKind.colon ≠ .eof),
    eval_clauseStatements (src := src), bindReply_assoc, bindReply_pure]
  rfl

theorem run_incremental_default_clause (d : Nat) (on : extra .default_clause = true) :
    Read.run (incremental extra) src (d + 1) .default_clause ctx pos =
      markReply .default_clause "default" pos (bindReply (importWord src ctx pos .kwDefault)
        fun kw p => clauseColon src ctx (Read.run (incremental extra) src d) kw.span.start none p) := by
  rw [Read.incremental_step (body := defaultClause) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos defaultClause = _
  rw [defaultClause, Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [Doc.eval_importMap, Doc.eval_seq, eval_importWord (src := src) (by decide : TokenKind.kwDefault ≠ .eof),
    eval_importRequired (src := src) (by decide : TokenKind.colon ≠ .eof), eval_clauseStatements (src := src),
    bindReply_assoc, bindReply_pure]
  rfl

theorem run_incremental_switch_statement (d : Nat) (on : extra .switch_statement = true) :
    Read.run (incremental extra) src (d + 1) .switch_statement ctx pos =
      markReply .switch_statement "switch" pos (bindReply (importWord src ctx pos .kwSwitch)
        fun kw p => switchOpen src ctx (Read.run (incremental extra) src d) kw.span.start p) := by
  rw [Read.incremental_step (body := switchStatement) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos switchStatement = _
  rw [switchStatement, Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [Doc.eval_importMap, Doc.eval_seq, Doc.eval_ref, eval_statementCondition (src := src), conditionReply,
    eval_importWord (src := src) (by decide : TokenKind.kwSwitch ≠ .eof), signatureDelimiter,
    bindReply_assoc, bindReply_pure, control_checked (· == .leftBrace)]
  rfl

end Spec.TypeScript.Full
