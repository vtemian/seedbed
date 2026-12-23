import Spec.TypeScript.Full.StatementConditionRun
import Spec.TypeScript.Full.ExportNamespaceRun

namespace Spec.TypeScript.Full

open Initial

def whileNode (ctx : Context) (start : Nat) (test body : Node) : Node :=
  .inContext ctx ⟨start, body.span.stop⟩ .whileStatement (.child test (.child body .nil))

def doNode (ctx : Context) (start : Nat) (body test : Node) (stop : Nat) : Node :=
  .inContext ctx ⟨start, stop⟩ .doStatement (.child body (.child test .nil))

def whileEnd (src : Source) (ctx : Context) (call : Call Value) (start pos : Nat)
    (test : Node) : Reply Node :=
  bindReply (branchBody src ctx pos call) fun body q => .hit (whileNode ctx start test body) q {}

def doEnd (src : Source) (ctx : Context) (d start pos : Nat) (body test : Node) : Reply Node :=
  bindReply (run grammar src d .do_while_terminator ctx pos) fun term q =>
    .hit (doNode ctx start body test term.stop) q {}

def loopEnd (src : Source) (ctx : Context) (call : Call Value) (d start pos : Nat)
    (body : Option Node) (test : Node) : Reply Node :=
  match body with
  | none => whileEnd src ctx call start pos test
  | some node => doEnd src ctx d start pos node test

def loopCondition (src : Source) (ctx : Context) (call : Call Value) (d start pos : Nat)
    (body : Option Node) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .leftParen) fun _ p =>
    bindReply (statementRead src ctx p call) fun test q =>
      bindReply (typeCloseRequired src ctx q .rightParen) fun _ stop =>
        loopEnd src ctx call d start stop body test

def doBody (src : Source) (ctx : Context) (call : Call Value) (d start pos : Nat) : Reply Node :=
  bindReply (branchBody src ctx pos call) fun body q =>
    bindReply (exportKeywordReply src ctx q .kwWhile true) fun _ p =>
      loopCondition src ctx call d start p (some body)

variable {src : Source} {call : Call Value} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

theorem doTerm_committed : run grammar src d .do_while_terminator ctx pos ≠ .fail .miss := by
  cases d with
  | zero => intro h; cases h
  | succ d =>
    rw [run_do_while_terminator_step]
    cases run grammar src d .terminator ctx pos with
    | hit => simp [markReply, choiceReply]
    | fail why => cases why <;> simp [markReply, choiceReply, insertedDoWhile]

theorem doTerm_bounds {term : Terminator} {stop : Nat} {tr : Derivation} (le : pos ≤ src.length)
    (hit : run grammar src d .do_while_terminator ctx pos = .hit term stop tr) :
    pos ≤ stop ∧ stop ≤ src.length := by
  cases d with
  | zero => cases hit
  | succ d =>
    rw [run_do_while_terminator_step] at hit
    cases h : run grammar src d .terminator ctx pos with
    | fail why =>
      rw [h] at hit
      cases why <;> cases hit
      exact ⟨Nat.le_refl _, le⟩
    | hit v q first =>
      rw [h] at hit
      cases hit
      apply checkedStopReply_bounds (d := d) (ctx := ctx) (v := stop) (tr := first) le
      cases d with
      | zero => cases h
      | succ d =>
        rw [run_terminator_step] at h
        rw [checkedStopReply]
        cases hs : scan src pos .normal ctx.mode <;> rw [hs] at h
        case error => cases h
        case ok =>
          simp only at h ⊢
          rw [h]
          rfl

theorem requiredWord_committed {k : TokenKind} :
    exportKeywordReply src ctx pos k true ≠ .fail .miss := by
  unfold exportKeywordReply
  split
  · simp
  split
  · split <;> simp
  · simp

private theorem eval_doWord :
    eval (owner := .do_statement) src call ctx pos (moduleKeyword .kwWhile) =
      exportKeywordReply src ctx pos .kwWhile true := by
  rw [eval_moduleKeyword .kwWhile (by decide), exportKeywordReply]
  cases scan src pos .normal ctx.mode <;> rfl

theorem run_incremental_while_statement (d : Nat) (on : extra .while_statement = true) :
    run (incremental extra) src (d + 1) .while_statement ctx pos =
      markReply .while_statement "loop" pos
        (bindReply (importWord src ctx pos .kwWhile) fun t q =>
          loopCondition src ctx (run (incremental extra) src d) d t.span.start q none) := by
  rw [run, incremental_step (body := whileStatement) on rfl]
  change eval src (run (incremental extra) src d) ctx pos whileStatement = _
  rw [whileStatement, eval_tag, ite_eq_left (by rfl)]
  simp only [eval_importMap, eval_seq, eval_statementCondition, eval_statementBody,
    eval_importWord (by decide : TokenKind.kwWhile ≠ .eof), conditionReply,
    bindReply_assoc, bindReply_pure, loopCondition, loopEnd, whileEnd, whileNode]

theorem run_incremental_do_statement (d : Nat) (on : extra .do_statement = true) :
    run (incremental extra) src (d + 1) .do_statement ctx pos =
      markReply .do_statement "loop" pos
        (bindReply (importWord src ctx pos .kwDo) fun t q =>
          doBody src ctx (run (incremental extra) src d) d t.span.start q) := by
  rw [run, incremental_step (body := doStatement) on rfl]
  change eval src (run (incremental extra) src d) ctx pos doStatement = _
  rw [doStatement, eval_tag, ite_eq_left (by rfl)]
  simp only [eval_importMap, eval_seq, eval_statementCondition, eval_statementBody, eval_doWord,
    eval_importWord (by decide : TokenKind.kwDo ≠ .eof), eval_ref, conditionReply,
    bindReply_assoc, bindReply_pure, loopCondition, loopEnd, doBody, doEnd, doNode,
    run, incremental_available (r := .do_while_terminator) rfl]

end Spec.TypeScript.Full
