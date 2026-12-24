import Proofs.TypeScript.Check.FullGenericHits
import Proofs.TypeScript.Check.FullChoiceHeritageCheck
import Proofs.TypeScript.Check.FullChoiceDecoratorCheck
import Spec.TypeScript.Full.CheckHeritageRank
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.checked

open Spec.TypeScript check_stack check_view

structure HeritageHits (env : Full.CheckEnv) (v : Full.Visit)
    (h d : Option Issue) : Prop where
  heritage : AllHits h (Full.ChoiceHeritageCheck.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))
  decorator : AllHits d (Full.ChoiceDecoratorCheck.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))

theorem HeritageHits.apply {env : Full.CheckEnv} {v : Full.Visit} {h d : Option Issue}
    (hits : HeritageHits env v h d) :
    Implements env v Full.HeritageCheck.classes.entries (fun best => do
      let best ← earlier best h
      earlier best d) := by
  intro b z previous
  change _ ⦃ r => Winner r (Full.runRanked
    (Full.ChoiceHeritageCheck.group.entries ++ Full.ChoiceDecoratorCheck.group.entries)
    env v z) ⦄
  rw [Full.runRanked_append]
  apply WP.spec_bind (AllHits.apply hits.heritage previous)
  intro x hx
  exact AllHits.apply hits.decorator hx

end seedbed_typescript.parser.full.checked
