import Spec.TypeScript.Full.StatementConditionRun

namespace Spec.TypeScript.Full

open Initial

def branchNode (ctx : Context) (start : Nat) (test yes : Node) (no : Option Node) : Node :=
  .inContext ctx ⟨start, (no.getD yes).span.stop⟩ .ifStatement
    (.child test (.child yes (.optional no .nil)))

def branchLast (ctx : Context) (start pos : Nat) (test yes : Node) (answer : Reply Node) : Reply Node :=
  bindReply (optReply pos (markReply .if_statement "else" pos answer))
    fun no stop => .hit (branchNode ctx start test yes no) stop {}

def branchElse (src : Source) (ctx : Context) (start pos : Nat) (call : Call Value)
    (test yes : Node) : Reply Node :=
  branchLast ctx start pos test yes (bindReply (importWord src ctx pos .kwElse) fun _ p =>
    branchBody src ctx p call)

abbrev BranchHead := Token × Node × Node

def branchAfterHead (src : Source) (ctx : Context) (pos : Nat) (call : Call Value)
    (answer : Reply BranchHead) : Reply Node :=
  bindReply (markReply .if_statement "then" pos answer)
    fun (kw, test, yes) p => branchElse src ctx kw.span.start p call test yes

def branchThen (src : Source) (ctx : Context) (pos : Nat) (call : Call Value)
    (kw : Token) (test : Node) : Reply BranchHead :=
  bindReply (branchBody src ctx pos call) fun yes q => .hit (kw, test, yes) q {}

def branchClose (src : Source) (ctx : Context) (pos : Nat) (call : Call Value)
    (kw : Token) (test : Node) : Reply BranchHead :=
  bindReply (typeCloseRequired src ctx pos .rightParen) fun _ q => branchThen src ctx q call kw test

def branchTest (src : Source) (ctx : Context) (pos : Nat) (call : Call Value)
    (kw : Token) : Reply BranchHead :=
  bindReply (statementRead src ctx pos call) fun test q => branchClose src ctx q call kw test

def branchOpen (src : Source) (ctx : Context) (pos : Nat) (call : Call Value)
    (kw : Token) : Reply BranchHead :=
  bindReply (typeCloseRequired src ctx pos .leftParen) fun _ q => branchTest src ctx q call kw

def ifReply (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  branchAfterHead src ctx pos call (bindReply (importWord src ctx pos .kwIf)
    fun kw q => branchOpen src ctx q call kw)

variable {src : Source} {call : Call Value} {ctx : Context} {pos q : Nat} {extra : Rule → Bool}
  {kw : Token} {test yes : Node} {first : Derivation}

theorem branchThen_hit (tr : Derivation) (stop : Nat)
    (hit : branchBody src ctx q call = .hit yes stop tr) :
    branchAfterHead src ctx pos call (prependReply first (branchThen src ctx q call kw test)) =
      prependReply ⟨first.tokens ++ tr.tokens,
        ⟨.if_statement, "then", pos, stop⟩ :: (first.marks ++ tr.marks)⟩
        (branchElse src ctx kw.span.start stop call test yes) := by
  rw [branchAfterHead, branchThen, hit, import_bind_hit, prependReply, prependReply, markReply, import_bind_hit]
  simp [Derivation.append]

private theorem keepBody (a : Reply Node) :
    bindReply a (fun v p => .hit v p {}) = a := by
  cases a <;> simp [bindReply, Derivation.append]

private theorem eval_elseBranch :
    eval src call ctx pos elseBranch = markReply .if_statement "else" pos
      (bindReply (importWord src ctx pos .kwElse) fun _ p => branchBody src ctx p call) := by
  rw [elseBranch, eval_tag, ite_eq_left (by rfl)]
  simp only [eval_map, eval_seq, eval_importWord (by decide : TokenKind.kwElse ≠ .eof),
    eval_statementBody, bindReply_assoc, bindReply_pure, keepBody]

private theorem eval_ifHead :
    eval src call ctx pos ifHead = markReply .if_statement "then" pos
      (bindReply (importWord src ctx pos .kwIf) fun kw q => branchOpen src ctx q call kw) := by
  rw [ifHead, eval_tag, ite_eq_left (by rfl)]
  simp only [eval_seq, eval_importWord (by decide : TokenKind.kwIf ≠ .eof), eval_statementCondition,
    eval_statementBody, conditionReply, bindReply_assoc, bindReply_pure]
  rfl

theorem run_incremental_if_statement (d : Nat) (on : extra .if_statement = true) :
    run (incremental extra) src (d + 1) .if_statement ctx pos =
      ifReply src ctx pos (run (incremental extra) src d) := by
  rw [run, incremental_step (body := ifStatement) on rfl]
  change eval src (run (incremental extra) src d) ctx pos ifStatement = _
  rw [ifStatement]
  simp only [eval_importMap, eval_seq, eval_ifHead, eval_opt, eval_elseBranch,
    bindReply_assoc, bindReply_pure]
  rfl

end Spec.TypeScript.Full
