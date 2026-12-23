import Spec.TypeScript.Combinators
import Spec.TypeScript.EvalScope
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def chainPending (d : Nat) : Failure :=
  if d = 0 then .exhausted else .pending .optional_suffix

def chainEntry (src : Source) (ctx : Context) (d pos : Nat) : Failure :=
  match scan src pos .normal ctx.mode with
  | .error e => .lexical e
  | .ok t => if t.kind = .questionDot then chainPending d else .miss

variable {src : Source} {extra : Rule → Bool} {ctx : Context} {pos d : Nat}

theorem chainPending_run (off : extra .optional_suffix = false) :
    run (incremental extra) src d .optional_suffix ctx pos = .fail (chainPending d) := by
  rw [run, incremental_pending rfl off]
  cases d <;> rfl

theorem run_incremental_optional_chain (d : Nat) (on : extra .optional_chain = true)
    (off : extra .optional_suffix = false) :
    run (incremental extra) src (d + 1) .optional_chain ctx pos =
      .fail (chainEntry src ctx d pos) := by
  rw [run, incremental_step (body := optionalChain) on rfl]
  change eval src (run (incremental extra) src d) ctx pos optionalChain = _
  rw [optionalChain, eval, eval, chainStart, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval,
    tok, eval, chainEntry]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases start : t.kind = .questionDot
    case neg => simp [start, markReply]
    have ne : t.kind ≠ .eof := by rw [start]; decide
    simp only [ite_eq_left (And.intro start ne), ite_eq_left start]
    rw [takenSuffix, eval, eval, eval_cut, eval_ref, chainPending_run off]
    cases d <;> rfl

theorem incremental_optional_chain_fail (d : Nat) (on : extra .optional_chain = true)
    (off : extra .optional_suffix = false) :
    ∃ why, run (incremental extra) src d .optional_chain ctx pos = .fail why := by
  cases d with
  | zero => exact ⟨.exhausted, rfl⟩
  | succ n => exact ⟨_, run_incremental_optional_chain n on off⟩

end Spec.TypeScript.Full
