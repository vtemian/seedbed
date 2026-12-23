import Spec.TypeScript.Full.PowerEval
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def powerRight (ctx : Context) (left : Node) (pos : Nat) (op : Token) (right : Reply Node) :
    Reply Node :=
  match cutReply op.span.stop right with
  | .fail why => .fail why
  | .hit value stop tr =>
    .hit (Node.binary ctx left .power op.span value) stop
      ⟨op :: tr.tokens, ⟨.exponentiation_expression, "power", pos, stop⟩ :: tr.marks⟩

def powerRest (src : Source) (ctx : Context) (first : Token) (left : Node) (pos : Nat)
    (right : Nat → Reply Node) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .power then
      if allowsPower ctx.mode first.kind then powerRight ctx left pos t (right t.span.stop)
      else .fail (.syntaxError first.span.start)
    else .hit left pos {}

def powerReply (src : Source) (ctx : Context) (pos : Nat)
    (unary : Reply Node) (right : Nat → Reply Node) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok first =>
    bindReply (markReply .exponentiation_expression "unary" pos unary)
      (fun left q => powerRest src ctx first left q right)

variable {src : Source} {call : Call Value} {ctx : Context} {pos q : Nat} {extra : Rule → Bool}

theorem eval_powerReply :
    eval src call ctx pos exponentiationExpression =
      powerReply src ctx pos (call .unary_expression ctx pos)
        (call .exponentiation_expression ctx) := by
  rw [exponentiationExpression, eval_mapWithContext, eval, powerBase, eval_tag,
    ite_eq_left (by rfl), eval, eval, eval, eval, powerReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok first =>
    dsimp only
    rw [eval, eval_ref]
    cases call .unary_expression ctx pos with
    | fail => rfl
    | hit left q tr =>
      dsimp only [bindReply, markReply, powerRest]
      rw [eval]
      cases hs : scan src q .normal ctx.mode with
      | error => rfl
      | ok t =>
        by_cases op : t.kind = .power
        case neg =>
          simp [op, powerIssue, markReply, eval_opt, eval_tag, eval, tok, hs, optReply,
            Derivation.append]
        have ne : t.kind ≠ .eof := by rw [op]; decide
        cases allowed : allowsPower ctx.mode first.kind with
        | false => simp [powerIssue, op, allowed, markReply]
        | true =>
          simp only [powerIssue, op, allowed, beq_self_eq_true, Bool.not_true, Bool.and_false,
            markReply, ↓reduceIte]
          rw [eval_opt, eval_tag, ite_eq_left (by rfl), eval, tok, eval, hs]
          simp only [ite_eq_left (And.intro op ne), eval_cut, eval_ref, powerRight]
          cases call .exponentiation_expression ctx t.span.stop with
          | hit => simp [cutReply, markReply, optReply, Derivation.append]
          | fail why => cases why <;> rfl

theorem run_incremental_exponentiation_expression (d : Nat)
    (on : extra .exponentiation_expression = true) :
    run (incremental extra) src (d + 1) .exponentiation_expression ctx pos =
      powerReply src ctx pos (run (incremental extra) src d .unary_expression ctx pos)
        (run (incremental extra) src d .exponentiation_expression ctx) := by
  rw [run, incremental_step (body := exponentiationExpression) on rfl]
  exact eval_powerReply (call := run (incremental extra) src d)

end Spec.TypeScript.Full
