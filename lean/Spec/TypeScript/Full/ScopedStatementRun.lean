import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.StatementConditionRun

namespace Spec.TypeScript.Full

open Initial

def scopedContext (ctx : Context) (inWith : Bool) : Context :=
  if inWith then ctx.enter .withStatement else ctx

def scopedNode (ctx : Context) (start : Nat) (inWith : Bool) (head body : Node) : Node :=
  if inWith then
    .inContext ctx ⟨start, body.span.stop⟩ .withStatement (.child head (.child body .nil))
  else
    .inContext ctx ⟨start, body.span.stop⟩ .labeledStatement (.child head (.child body .nil))

def scopedBody (src : Read.Input) (ctx : Context) (start pos : Nat) (call : Call Value)
    (inWith : Bool) (head : Node) : Reply Node :=
  bindReply (branchBody src (scopedContext ctx inWith) pos call)
    fun body q => .hit (scopedNode ctx start inWith head body) q {}

def withClose (src : Read.Input) (ctx : Context) (start pos : Nat)
    (call : Call Value) (test : Node) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .rightParen)
    fun _ p => scopedBody src ctx start p call true test

def withTest (src : Read.Input) (ctx : Context) (start pos : Nat) (call : Call Value) : Reply Node :=
  bindReply (statementRead src ctx pos call) fun test q => withClose src ctx start q call test

def withOpen (src : Read.Input) (ctx : Context) (start pos : Nat) (call : Call Value) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .leftParen) fun _ p => withTest src ctx start p call

def withReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  markReply .with_statement "body" pos (bindReply (importWord src ctx pos .kwWith)
    fun kw p => withOpen src ctx kw.span.start p call)

def afterLabel (src : Read.Input) (ctx : Context) (pos : Nat)
    (call : Call Value) (id : Node) : Reply Node :=
  bindReply (importToken src ctx pos .colon) fun _ p => scopedBody src ctx id.span.start p call false id

def labelledReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  markReply .labelled_statement "label" pos
    (bindReply (call .label_identifier ctx pos) fun id p => afterLabel src ctx p call id)

variable {src : Read.Input} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem run_incremental_with_statement (d : Nat) (on : extra .with_statement = true) :
    Read.run (incremental extra) src (d + 1) .with_statement ctx pos =
      withReply src ctx pos (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := withStatement) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos withStatement = _
  rw [withStatement,
    Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [Doc.eval_importMap, Doc.eval_seq, eval_importWord (src := src) (by decide : TokenKind.kwWith ≠ .eof),
    eval_statementCondition (src := src), conditionReply, Doc.eval_within, eval_statementBody (src := src),
    bindReply_assoc, bindReply_pure]
  rfl

theorem run_incremental_labelled_statement (d : Nat) (on : extra .labelled_statement = true) :
    Read.run (incremental extra) src (d + 1) .labelled_statement ctx pos =
      labelledReply src ctx pos (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := labelledStatement) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos labelledStatement = _
  rw [labelledStatement,
    Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [Doc.eval_importMap, Doc.eval_seq, eval_importToken (src := src) (by decide : TokenKind.colon ≠ .eof),
    Doc.eval_ref, eval_statementBody (src := src), bindReply_assoc, bindReply_pure]
  rfl

end Spec.TypeScript.Full
