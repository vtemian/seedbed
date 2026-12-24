import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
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

def thisParameterReply (src : Read.Input) (ctx : Context) (pos : Nat) (child : Nat → Reply Node) :
    Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok kw =>
    if kw.kind = .kwThis then thisParameterFinish ctx pos kw (child kw.span.stop) else .fail .miss

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem eval_thisParameter :
    Doc.eval src.entry src.bytes call ctx pos thisParameter = thisParameterReply src ctx pos (call .annotation ctx) := by
  rw [thisParameter, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext, Doc.eval, tok, Doc.eval, thisParameterReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .kwThis
    · have htok : t.kind = .kwThis ∧ t.kind ≠ .eof := ⟨hk, by rw [hk]; decide⟩
      simp only [ite_eq_left htok, ite_eq_left hk]
      rw [Doc.eval, Doc.eval_opt, Doc.eval_ref, thisParameterFinish]
      cases optReply t.span.stop (call .annotation ctx t.span.stop) with
      | fail => rfl
      | hit => simp [Doc.eval_here, markReply, Derivation.append]
    · simp [hk, markReply]

theorem run_incremental_this_parameter (d : Nat) (on : extra .this_parameter = true) :
    Read.run (incremental extra) src (d + 1) .this_parameter ctx pos =
      thisParameterReply src ctx pos (Read.run (incremental extra) src d .annotation ctx) := by
  rw [Read.incremental_step (body := thisParameter) on rfl (by decide), Read.eval]
  exact eval_thisParameter (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
