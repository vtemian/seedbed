import Proofs.TypeScript.Check.FullSignatureHits
import Proofs.TypeScript.Check.FullChoiceConstructorCheck
import Proofs.TypeScript.Check.FullChoiceMethodCheck
import Proofs.TypeScript.Check.FullChoiceGeneratorCheck
import Spec.TypeScript.Full.CheckMethodRank
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.checked

open Spec.TypeScript check_stack check_view

structure MethodHits (env : Full.CheckEnv) (v : Full.Visit)
    (c m g : Option Issue) : Prop where
  ctor : AllHits c (Full.ChoiceConstructorCheck.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))
  method : AllHits m (Full.ChoiceMethodCheck.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))
  generator : AllHits g (Full.ChoiceGeneratorCheck.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))

theorem MethodHits.apply {env : Full.CheckEnv} {v : Full.Visit} {ctor method generator : Option Issue}
    (hits : MethodHits env v ctor method generator) :
    Implements env v Full.MethodCheck.methods.entries (fun best => do
      let best ← earlier best ctor
      let best ← earlier best method
      earlier best generator) := by
  intro b z previous
  change _ ⦃ r => Winner r (Full.runRanked
    ((Full.ChoiceConstructorCheck.group.entries ++ Full.ChoiceMethodCheck.group.entries) ++
      Full.ChoiceGeneratorCheck.group.entries) env v z) ⦄
  rw [Full.runRanked_append, Full.runRanked_append]
  apply WP.spec_bind (AllHits.apply hits.ctor previous)
  intro x hx
  apply WP.spec_bind (AllHits.apply hits.method hx)
  intro y hy
  exact AllHits.apply hits.generator hy

end seedbed_typescript.parser.full.checked
