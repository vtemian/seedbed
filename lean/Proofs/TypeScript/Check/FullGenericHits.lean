import Proofs.TypeScript.Check.FullMethodHits
import Proofs.TypeScript.Check.FullChoiceGenericParameter
import Proofs.TypeScript.Check.FullChoiceReservedTypeName
import Proofs.TypeScript.Check.FullChoiceAngleList
import Spec.TypeScript.Full.CheckGenericRank
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.checked

open Spec.TypeScript check_stack check_view

structure GenericHits (env : Full.CheckEnv) (v : Full.Visit)
    (p d a : Option Issue) : Prop where
  genericParameter : AllHits p (Full.ChoiceGenericParameter.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))
  reservedName : AllHits d (Full.ChoiceReservedTypeName.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))
  angles : AllHits a (Full.ChoiceAngleList.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))

theorem GenericHits.apply {env : Full.CheckEnv} {v : Full.Visit} {hits : Candidates}
    (exactHits : GenericHits env v hits.generic_parameter hits.reserved_name hits.angles) :
    Implements env v Full.GenericCheck.generics.entries (generics hits) := by
  intro b z previous
  rw [generics]
  change _ ⦃ r => Winner r (Full.runRanked
    ((Full.ChoiceGenericParameter.group.entries ++ Full.ChoiceReservedTypeName.group.entries) ++
      Full.ChoiceAngleList.group.entries) env v z) ⦄
  rw [Full.runRanked_append, Full.runRanked_append]
  apply WP.spec_bind (AllHits.apply exactHits.genericParameter previous)
  intro x hx
  apply WP.spec_bind (AllHits.apply exactHits.reservedName hx)
  intro y hy
  exact AllHits.apply exactHits.angles hy

end seedbed_typescript.parser.full.checked
