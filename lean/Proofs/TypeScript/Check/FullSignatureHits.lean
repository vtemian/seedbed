import Proofs.TypeScript.Check.FullChoiceParameterCheck
import Proofs.TypeScript.Check.FullChoiceReceiverCheck
import Proofs.TypeScript.Check.FullChoiceAccessorCheck
import Spec.TypeScript.Full.CheckSignatureRank
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.checked

open Spec.TypeScript check_stack check_view

structure SignatureHits (env : Full.CheckEnv) (v : Full.Visit)
    (p r a : Option Issue) : Prop where
  parameters : AllHits p (Full.ChoiceParameterCheck.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))
  receiver : AllHits r (Full.ChoiceReceiverCheck.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))
  accessor : AllHits a (Full.ChoiceAccessorCheck.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))

theorem SignatureHits.append {env : Full.CheckEnv} {v : Full.Visit} {p r a : Option Issue}
    (ok : SignatureHits env v p r a) :
    Implements env v Full.SignatureCheck.signatures.entries (fun best => do
      let best ← earlier best p
      let best ← earlier best r
      earlier best a) := by
  intro b z previous
  change _ ⦃ next => Winner next (Full.runRanked
    ((Full.ChoiceParameterCheck.group.entries ++ Full.ChoiceReceiverCheck.group.entries) ++
      Full.ChoiceAccessorCheck.group.entries) env v z) ⦄
  rw [Full.runRanked_append, Full.runRanked_append]
  apply WP.spec_bind (AllHits.apply ok.parameters previous)
  intro x hx
  apply WP.spec_bind (AllHits.apply ok.receiver hx)
  intro y hy
  exact AllHits.apply ok.accessor hy

end seedbed_typescript.parser.full.checked
