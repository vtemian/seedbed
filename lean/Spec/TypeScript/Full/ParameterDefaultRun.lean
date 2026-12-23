import Spec.TypeScript.Combinators
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def typePending (d : Nat) : Failure :=
  if d = 0 then .exhausted else .pending .type

def parameterDefaultReply (src : Source) (ctx : Context) (pos d : Nat) : Reply (Option Node) :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t => if t.kind = .equal then .fail (typePending d) else .hit none pos {}

variable {src : Source} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

theorem typePending_run (off : extra .type = false) :
    run (incremental extra) src d .type ctx pos = .fail (typePending d) := by
  rw [run, incremental_pending rfl off]
  cases d <;> rfl

theorem eval_opt_parameterDefault (off : extra .type = false) :
    eval src (run (incremental extra) src d) ctx pos (opt parameterDefault) =
      parameterDefaultReply src ctx pos d := by
  rw [eval_opt, parameterDefault, eval_tag, ite_eq_left (by rfl), eval, eval, tok, eval,
    parameterDefaultReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .equal
    case neg => simp [hk, markReply, optReply]
    have ne : t.kind ≠ .eof := by rw [hk]; decide
    simp only [ite_eq_left (And.intro hk ne), ite_eq_left hk]
    rw [eval_cut, eval_ref, typePending_run off]
    cases d <;> rfl

end Spec.TypeScript.Full
