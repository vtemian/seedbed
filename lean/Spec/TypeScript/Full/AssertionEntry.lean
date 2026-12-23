import Spec.TypeScript.Full.Incremental
import Spec.TypeScript.Full.TypeAssertionEval

namespace Spec.TypeScript.Full

open Initial

def assertionEntry (src : Source) (ctx : Context) (d pos : Nat) : Failure :=
  if ctx.mode = .tsx then .miss else
    match scan src pos .normal ctx.mode with
    | .error e => .lexical e
    | .ok t =>
      if t.kind = .less then
        if d = 0 then .exhausted else .pending .type
      else .miss

theorem run_incremental_type_assertion {src : Source} {ctx : Context} {pos : Nat}
    {extra : Rule → Bool} (d : Nat) (on : extra .type_assertion = true)
    (off : extra .type = false) :
    run (incremental extra) src (d + 1) .type_assertion ctx pos =
      .fail (assertionEntry src ctx d pos) := by
  rw [run, incremental_step (body := typeAssertion) on rfl]
  change eval src (run (incremental extra) src d) ctx pos typeAssertion = _
  rw [assertionEntry]
  cases mode : ctx.mode with
  | tsx => exact typeAssertion_tsx mode
  | ts =>
    rw [typeAssertion, eval_tag, ite_eq_left (by simp [enabled, Rule.alts, group, mode]),
      eval_mapWithContext, eval, tok, eval, mode]
    cases scan src pos .normal .ts with
    | error => rfl
    | ok t =>
      by_cases angle : t.kind = .less
      case neg => simp [angle, markReply]
      have ne : t.kind ≠ .eof := by rw [angle]; decide
      simp only [ite_eq_left (And.intro angle ne), ite_eq_left angle]
      rw [eval_cut, eval, eval_ref, run, incremental_pending rfl off]
      cases d <;> rfl

end Spec.TypeScript.Full
