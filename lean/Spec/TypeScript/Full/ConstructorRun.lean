import Spec.TypeScript.Full.Incremental
import Spec.TypeScript.Full.NewEval

namespace Spec.TypeScript.Full

open Initial

def constructorFinish (src : Source) (ctx : Context) (kw : Token) (value : Node) (pos : Nat) :
    Reply (Token × Node) :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .questionDot then .fail (.syntaxError t.span.start)
    else .hit (kw, value) pos {}

def constructorPeek (src : Source) (ctx : Context) (kw : Token) (member : Reply Node) :
    Reply (Token × Node) :=
  match scan src kw.span.stop .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .dot then .fail .miss
    else if t.kind == .eof || primaryLead ctx t.kind then
      bindReply (cutReply kw.span.stop member) (constructorFinish src ctx kw)
    else .fail (.syntaxError t.span.start)

def constructorReply (src : Source) (ctx : Context) (pos : Nat) (member : Nat → Reply Node) :
    Reply (Token × Node) :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok kw =>
    if kw.kind = .kwNew then
      markReply .new_expression "constructor" pos (prependReply {tokens := [kw]}
        (constructorPeek src ctx kw (member kw.span.stop)))
    else .fail .miss

def constructReply (ctx : Context) (args : Nat → Reply Delimited)
    (pair : Token × Node) (pos : Nat) : Reply Node :=
  bindReply (optReply pos (markReply .new_expression "arguments" pos (args pos)))
    (fun values stop => .hit (Node.construct ctx pair.1 pair.2 values stop) stop {})

def newReply (src : Source) (ctx : Context) (pos : Nat) (member : Nat → Reply Node)
    (args : Nat → Reply Delimited) : Reply Node :=
  bindReply (constructorReply src ctx pos member) (constructReply ctx args)

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem eval_constructorHead :
    eval src call ctx pos constructorHead =
      constructorReply src ctx pos (call .member_expression ctx) := by
  rw [constructorHead, eval_tag, ite_eq_left (by rfl), eval, eval, tok, eval, constructorReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok kw =>
    by_cases start : kw.kind = .kwNew
    case neg => simp [start, markReply]
    have ne : kw.kind ≠ .eof := by rw [start]; decide
    simp only [ite_eq_left (And.intro start ne), ite_eq_left start]
    rw [eval, constructorLead, eval, eval, eval, constructorPeek]
    cases scan src kw.span.stop .normal ctx.mode with
    | error => rfl
    | ok t =>
      by_cases dot : t.kind = .dot
      · simp [dot, markReply, prependReply]
      by_cases valid : (t.kind == .eof || primaryLead ctx t.kind) = true
      case neg => simp [dot, valid, markReply, prependReply]
      have lead : (t.kind != .dot) = true := bne_iff_ne.mpr dot
      simp only [ite_eq_left lead, ite_eq_left valid, ite_eq_right dot]
      rw [eval, eval_cut, eval_ref]
      cases cutReply kw.span.stop (call .member_expression ctx kw.span.stop) with
      | fail => rfl
      | hit head q tr =>
        simp only [constructorEnd, eval, bindReply, constructorFinish]
        cases scan src q .normal ctx.mode with
        | error => rfl
        | ok right =>
          by_cases chain : right.kind = .questionDot <;>
            simp [chain, markReply, prependReply, Derivation.append]

theorem eval_newExpression :
    eval src call ctx pos newExpression =
      newReply src ctx pos (call .member_expression ctx) (call .arguments ctx) := by
  rw [newExpression, eval_mapWithContext, eval, eval_constructorHead, newReply]
  cases constructorReply src ctx pos (call .member_expression ctx) with
  | fail => rfl
  | hit pair q first =>
    dsimp only
    rw [eval, eval_opt, constructorArguments, eval_tag, ite_eq_left (by rfl), eval_ref]
    simp only [bindReply, constructReply, eval_here]
    cases optReply q (markReply .new_expression "arguments" q (call .arguments ctx q)) <;> rfl

theorem run_incremental_new_expression (d : Nat) (on : extra .new_expression = true) :
    run (incremental extra) src (d + 1) .new_expression ctx pos =
      newReply src ctx pos (run (incremental extra) src d .member_expression ctx)
        (run (incremental extra) src d .arguments ctx) := by
  rw [run, incremental_step (body := newExpression) on rfl]
  exact eval_newExpression (call := run (incremental extra) src d)

end Spec.TypeScript.Full
