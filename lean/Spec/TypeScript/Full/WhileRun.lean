import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadExportNamespaceRun
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadJump
import Spec.TypeScript.Full.ReadSigned
import Spec.TypeScript.Full.ReadStage
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadTerminator
import Spec.TypeScript.Full.StatementConditionRun
import Spec.TypeScript.Full.ExportNamespaceRun

namespace Spec.TypeScript.Full

open Initial

def whileNode (ctx : Context) (start : Nat) (test body : Node) : Node :=
  .inContext ctx ⟨start, body.span.stop⟩ .whileStatement (.child test (.child body .nil))

def doNode (ctx : Context) (start : Nat) (body test : Node) (stop : Nat) : Node :=
  .inContext ctx ⟨start, stop⟩ .doStatement (.child body (.child test .nil))

def whileEnd (src : Read.Input) (ctx : Context) (call : Call Value) (start pos : Nat)
    (test : Node) : Reply Node :=
  bindReply (branchBody src ctx pos call) fun body q => .hit (whileNode ctx start test body) q {}

def doEnd (src : Read.Input) (ctx : Context) (d start pos : Nat) (body test : Node) : Reply Node :=
  bindReply (Read.run grammar src d .do_while_terminator ctx pos) fun term q =>
    .hit (doNode ctx start body test term.stop) q {}

def loopEnd (src : Read.Input) (ctx : Context) (call : Call Value) (d start pos : Nat)
    (body : Option Node) (test : Node) : Reply Node :=
  match body with
  | none => whileEnd src ctx call start pos test
  | some node => doEnd src ctx d start pos node test

def loopCondition (src : Read.Input) (ctx : Context) (call : Call Value) (d start pos : Nat)
    (body : Option Node) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .leftParen) fun _ p =>
    bindReply (statementRead src ctx p call) fun test q =>
      bindReply (typeCloseRequired src ctx q .rightParen) fun _ stop =>
        loopEnd src ctx call d start stop body test

def doBody (src : Read.Input) (ctx : Context) (call : Call Value) (d start pos : Nat) : Reply Node :=
  bindReply (branchBody src ctx pos call) fun body q =>
    bindReply (Read.exportKeywordReply src ctx q .kwWhile true) fun _ p =>
      loopCondition src ctx call d start p (some body)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

theorem doTerm_committed : Read.run grammar src d .do_while_terminator ctx pos ≠ .fail .miss := by
  cases d with
  | zero => intro h; cases h
  | succ d =>
    rw [Read.run_do_while_terminator_step]
    cases Read.run grammar src d .terminator ctx pos with
    | hit => simp [markReply, choiceReply]
    | fail why => cases why <;> simp [markReply, choiceReply, insertedDoWhile]

theorem doTerm_bounds {term : Terminator} {stop : Nat} {tr : Derivation} (le : pos ≤ src.bytes.length)
    (hit : Read.run grammar src d .do_while_terminator ctx pos = .hit term stop tr) :
    pos ≤ stop ∧ stop ≤ src.bytes.length := by
  cases d with
  | zero => cases hit
  | succ d =>
    rw [Read.run_do_while_terminator_step] at hit
    cases h : Read.run grammar src d .terminator ctx pos with
    | fail why =>
      rw [h] at hit
      cases why <;> cases hit
      exact ⟨Nat.le_refl _, le⟩
    | hit v q first =>
      rw [h] at hit
      cases hit
      apply Read.checkedStopReply_bounds (d := d) (ctx := ctx) (v := stop) (tr := first) le
      cases d with
      | zero => cases h
      | succ d =>
        rw [Read.run_terminator_step] at h
        rw [Read.checkedStopReply]
        cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal <;> rw [hs] at h
        case error => cases h
        case ok =>
          simp only at h ⊢
          rw [h]
          rfl

theorem requiredWord_committed {k : TokenKind} :
    Read.exportKeywordReply src ctx pos k true ≠ .fail .miss := by
  unfold Read.exportKeywordReply
  split
  · simp
  split
  · split <;> simp
  · simp

private theorem eval_doWord :
    Doc.eval (owner := .do_statement) src.entry src.bytes call ctx pos (moduleKeyword .kwWhile) =
      Read.exportKeywordReply src ctx pos .kwWhile true := by
  rw [Read.eval_moduleKeyword (src := src) .kwWhile (by decide), Read.exportKeywordReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal <;> rfl

theorem run_incremental_while_statement (d : Nat) (on : extra .while_statement = true) :
    Read.run (incremental extra) src (d + 1) .while_statement ctx pos =
      markReply .while_statement "loop" pos
        (bindReply (importWord src ctx pos .kwWhile) fun t q =>
          loopCondition src ctx (Read.run (incremental extra) src d) d t.span.start q none) := by
  rw [Read.incremental_step (body := whileStatement) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos whileStatement = _
  rw [whileStatement, Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [Doc.eval_importMap, Doc.eval_seq, eval_statementCondition (src := src), eval_statementBody (src := src),
    eval_importWord (src := src) (by decide : TokenKind.kwWhile ≠ .eof), conditionReply,
    bindReply_assoc, bindReply_pure, loopCondition, loopEnd, whileEnd, whileNode]

theorem run_incremental_do_statement (d : Nat) (on : extra .do_statement = true) :
    Read.run (incremental extra) src (d + 1) .do_statement ctx pos =
      markReply .do_statement "loop" pos
        (bindReply (importWord src ctx pos .kwDo) fun t q =>
          doBody src ctx (Read.run (incremental extra) src d) d t.span.start q) := by
  rw [Read.incremental_step (body := doStatement) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos doStatement = _
  rw [doStatement, Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [Doc.eval_importMap, Doc.eval_seq, eval_statementCondition (src := src), eval_statementBody (src := src), eval_doWord (src := src),
    eval_importWord (src := src) (by decide : TokenKind.kwDo ≠ .eof), Doc.eval_ref, conditionReply,
    bindReply_assoc, bindReply_pure, loopCondition, loopEnd, doBody, doEnd, doNode,
    Read.incremental_available (r := .do_while_terminator) rfl]

end Spec.TypeScript.Full
