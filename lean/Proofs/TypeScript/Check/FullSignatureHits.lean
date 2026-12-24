import Proofs.TypeScript.Check.FullChoiceParameterCheck
import Proofs.TypeScript.Check.FullChoiceReceiverCheck
import Proofs.TypeScript.Check.FullChoiceParameterProperty
import Proofs.TypeScript.Check.FullChoiceAccessorCheck
import Spec.TypeScript.Full.CheckFlowRank
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.checked

open Spec.TypeScript check_stack check_view

structure SignatureHits (env : Full.CheckEnv) (v : Full.Visit)
    (p r o a : Option Issue) : Prop where
  parameters : AllHits p (Full.ChoiceParameterCheck.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))
  receiver : AllHits r (Full.ChoiceReceiverCheck.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))
  property : AllHits o (Full.ChoiceParameterProperty.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))
  accessor : AllHits a (Full.ChoiceAccessorCheck.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))

theorem SignatureHits.join {env : Full.CheckEnv} {v : Full.Visit} {p r o a : Option Issue}
    (ok : SignatureHits env v p r o a) {middle : Option Issue → Result (Option Issue)}
    (between : Implements env v Full.SuspensionCheck.entries middle) :
    Implements env v Full.FlowCheck.signatures.entries (fun best => do
      let best ← earlier best p
      let best ← earlier best r
      let best ← earlier best o
      let best ← middle best
      earlier best a) := by
  have params : Implements env v Full.ChoiceParameterCheck.group.entries
      (fun best => earlier best p) := AllHits.apply ok.parameters
  have receive : Implements env v Full.ChoiceReceiverCheck.group.entries
      (fun best => earlier best r) := AllHits.apply ok.receiver
  have owned : Implements env v Full.ChoiceParameterProperty.group.entries
      (fun best => earlier best o) := AllHits.apply ok.property
  have access : Implements env v Full.ChoiceAccessorCheck.group.entries
      (fun best => earlier best a) := AllHits.apply ok.accessor
  intro b z previous
  exact (params.append (receive.append (owned.append (between.append access)))) previous

end seedbed_typescript.parser.full.checked
