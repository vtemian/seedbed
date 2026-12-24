import Proofs.TypeScript.Check.FullHeritageHits
import Proofs.TypeScript.Check.FullChoiceTypeContext
import Proofs.TypeScript.Check.FullChoicePredicateCheck
import Proofs.TypeScript.Check.FullChoiceTypeOperatorCheck
import Spec.TypeScript.Full.CheckTypeRank
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.checked

open Spec.TypeScript check_stack check_view

structure TypeHits (env : Full.CheckEnv) (v : Full.Visit)
    (c p o : Option Issue) : Prop where
  context : AllHits c (Full.ChoiceTypeContext.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))
  predicate : AllHits p (Full.ChoicePredicateCheck.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))
  operator : AllHits o (Full.ChoiceTypeOperatorCheck.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))

variable {env : Full.CheckEnv} {v : Full.Visit} {c p o : Option Issue}

theorem TypeHits.pre (hits : TypeHits env v c p o) :
    Implements env v Full.TypeCheck.context.entries (fun best => do
      let best ← earlier best c
      earlier best p) := by
  intro b z previous
  change _ ⦃ r => Winner r (Full.runRanked
    (Full.ChoiceTypeContext.group.entries ++ Full.ChoicePredicateCheck.group.entries)
    env v z) ⦄
  rw [Full.runRanked_append]
  apply WP.spec_bind (AllHits.apply hits.context previous)
  intro x hx
  exact AllHits.apply hits.predicate hx

theorem TypeHits.post (hits : TypeHits env v c p o) :
    Implements env v Full.ChoiceTypeOperatorCheck.group.entries
      (fun best => earlier best o) := by
  intro b z previous
  exact AllHits.apply hits.operator previous

end seedbed_typescript.parser.full.checked
