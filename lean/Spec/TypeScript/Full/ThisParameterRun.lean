import Spec.TypeScript.Full.Incremental
import Spec.TypeScript.Full.ParameterEval

namespace Spec.TypeScript.Full

open Initial

def thisParameterFinish (ctx : Context) (pos : Nat) (kw : Token) (child : Reply Node) : Reply Node :=
  match optReply kw.span.stop child with
  | .fail why => .fail why
  | .hit ty stop tr =>
    .hit (Node.thisParameter ctx kw ty stop) stop
      ⟨kw :: tr.tokens, ⟨.this_parameter, "this", pos, stop⟩ :: tr.marks⟩

def thisParameterReply (src : Source) (ctx : Context) (pos : Nat) (child : Nat → Reply Node) :
    Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok kw =>
    if kw.kind = .kwThis then thisParameterFinish ctx pos kw (child kw.span.stop) else .fail .miss

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem eval_thisParameter :
    eval src call ctx pos thisParameter = thisParameterReply src ctx pos (call .annotation ctx) := by
  rw [thisParameter, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval, tok, eval, thisParameterReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .kwThis
    · have htok : t.kind = .kwThis ∧ t.kind ≠ .eof := ⟨hk, by rw [hk]; decide⟩
      simp only [ite_eq_left htok, ite_eq_left hk]
      rw [eval, eval_opt, eval_ref, thisParameterFinish]
      cases optReply t.span.stop (call .annotation ctx t.span.stop) with
      | fail => rfl
      | hit => simp [eval_here, markReply, Derivation.append]
    · simp [hk, markReply]

theorem run_incremental_this_parameter (d : Nat) (on : extra .this_parameter = true) :
    run (incremental extra) src (d + 1) .this_parameter ctx pos =
      thisParameterReply src ctx pos (run (incremental extra) src d .annotation ctx) := by
  rw [run, incremental_step (body := thisParameter) on rfl]
  exact eval_thisParameter (call := run (incremental extra) src d)

end Spec.TypeScript.Full
