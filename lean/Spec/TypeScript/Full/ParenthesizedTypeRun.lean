import Spec.TypeScript.Full.TypeCloseRun

namespace Spec.TypeScript.Full

open Initial

def typeGroupFinish (src : Source) (ctx : Context) (pos : Nat) (left : Token) (child : Reply Node) :
    Reply Node :=
  match cutReply left.span.stop child with
  | .fail why => .fail why
  | .hit value q first =>
    match typeCloseReply src ctx q .rightParen with
    | .fail why => .fail why
    | .hit right stop last =>
      .hit (Node.inContext ctx ⟨left.span.start, right.span.stop⟩ .parenthesizedType (.child value .nil))
        stop ⟨left :: (first.tokens ++ last.tokens),
          ⟨.parenthesized_type, "group", pos, stop⟩ :: (first.marks ++ last.marks)⟩

def typeGroupReply (src : Source) (ctx : Context) (pos : Nat) (child : Nat → Reply Node) :
    Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok left =>
    if left.kind = .leftParen then typeGroupFinish src ctx pos left (child left.span.stop)
    else .fail .miss

variable {src : Source} {ctx : Context} {pos : Nat} {call : Call Value} {extra : Rule → Bool}

theorem eval_parenthesizedType :
    eval src call ctx pos parenthesizedType = typeGroupReply src ctx pos (call .type ctx) := by
  rw [parenthesizedType, eval_tag, ite_eq_left (by rfl), eval_mapWithContext,
    Form.delimited, eval, eval, tok, eval, typeGroupReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok left =>
    by_cases hk : left.kind = .leftParen
    · have he : left.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      rw [eval, eval_cut, eval_ref, typeGroupFinish]
      cases cutReply left.span.stop (call .type ctx left.span.stop) with
      | fail => rfl
      | hit value q first =>
        simp only [eval_cut, typeParenClose, eval_typeCloseReply (kind := .rightParen) (by decide)]
        cases close : typeCloseReply src ctx q .rightParen with
        | fail why =>
          cases why <;> first | rfl | exact False.elim (typeCloseReply_committed close)
        | hit => simp [markReply, cutReply, Enclosed.span, Derivation.append]
    · simp [hk, markReply]

theorem run_incremental_parenthesized_type (d : Nat) (on : extra .parenthesized_type = true) :
    run (incremental extra) src (d + 1) .parenthesized_type ctx pos =
      typeGroupReply src ctx pos (run (incremental extra) src d .type ctx) := by
  rw [run, incremental_step (body := parenthesizedType) on rfl]
  exact eval_parenthesizedType (call := run (incremental extra) src d)

end Spec.TypeScript.Full
