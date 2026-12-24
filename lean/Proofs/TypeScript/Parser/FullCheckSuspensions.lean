import Proofs.TypeScript.Parser.FullCheckWrites
import Proofs.TypeScript.Check.FullSuspension
import Spec.TypeScript.Full.CheckSuspensionRank
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.checked

open Spec.TypeScript check_stack

theorem suspensions_spec {env : Full.CheckEnv} {v : Full.Visit} {hits : Candidates}
    (waits : hits.waits.view = Full.SuspensionCheck.waitRuns env v)
    (yields : hits.yields.map specSpan = Full.SuspensionCheck.yielded.run env v)
    (defaults : hits.defaults.view = Full.SuspensionCheck.defaultRuns env v) :
    Implements env v Full.SuspensionCheck.entries (suspensions hits) := by
  have s0 := @record_slot env v AWAIT_CONTEXT Full.SuspensionCheck.context _
    (by unfold AWAIT_CONTEXT; exact Full.SuspensionCheck.context_index)
    (congrArg Full.SuspensionCheck.Waits.context waits)
  have s1 := @record_slot env v AWAIT_STATIC Full.SuspensionCheck.inStatic _
    (by unfold AWAIT_STATIC; exact Full.SuspensionCheck.static_index)
    (congrArg Full.SuspensionCheck.Waits.inStatic waits)
  have s2 := @record_slot env v AWAIT_SCRIPT Full.SuspensionCheck.script _
    (by unfold AWAIT_SCRIPT; exact Full.SuspensionCheck.script_index)
    (congrArg Full.SuspensionCheck.Waits.script waits)
  have s3 := @record_slot env v YIELD_CONTEXT Full.SuspensionCheck.yielded _
    (by unfold YIELD_CONTEXT; exact Full.SuspensionCheck.yielded_index)
    yields
  have s4 := @record_slot env v DEFAULT_AWAIT Full.SuspensionCheck.defaultAwait _
    (by unfold DEFAULT_AWAIT; exact Full.SuspensionCheck.default_await_index)
    (congrArg Full.SuspensionCheck.Defaults.awaits defaults)
  have s5 := @record_slot env v DEFAULT_YIELD Full.SuspensionCheck.defaultYield _
    (by unfold DEFAULT_YIELD; exact Full.SuspensionCheck.default_yield_index)
    (congrArg Full.SuspensionCheck.Defaults.yields defaults)
  intro best answer prior
  rw [suspensions]
  have combined := (
    s0.append (s1.append (s2.append (s3.append (s4.append s5))))) prior
  rw [show AWAIT_CONTEXT.val = 86 by unfold AWAIT_CONTEXT; rfl,
    show AWAIT_STATIC.val = 87 by unfold AWAIT_STATIC; rfl,
    show AWAIT_SCRIPT.val = 88 by unfold AWAIT_SCRIPT; rfl,
    show YIELD_CONTEXT.val = 89 by unfold YIELD_CONTEXT; rfl,
    show DEFAULT_AWAIT.val = 90 by unfold DEFAULT_AWAIT; rfl,
    show DEFAULT_YIELD.val = 91 by unfold DEFAULT_YIELD; rfl] at combined
  exact combined

end seedbed_typescript.parser.full.checked
