import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.ChoicePredicateCheck

def group : ChoiceGroup .predicate_check :=
  ⟨predicateIssue, rfl,
    [(⟨"placement", by decide⟩, 196),
     (⟨"rest", by decide⟩, 197),
     (⟨"binding", by decide⟩, 198),
     (⟨"missing", by decide⟩, 199)], by decide⟩

private def following : List SyntaxCheck :=
  predicateChecks ++
    indexChecks ++
    typeOperatorChecks ++
    placementChecks ++
    ambientChecks ++
    ambientModuleChecks ++
    namespaceChecks ++
    importClauseChecks ++
    importArgumentChecks ++
    attributeChecks ++
    regexChecks ++
    variableChecks ++
    localChecks ++
    dialectChecks ++
    dynamicNameChecks ++
    formChecks

private theorem suffix : syntaxChecks.drop 196 = following := by
  have tail : following <:+ syntaxChecks := by
    simp only [syntaxChecks, following, List.append_assoc]
    repeat' first | exact ⟨[], rfl⟩ | apply List.suffix_append_of_suffix
  rw [List.suffix_iff_eq_drop, checkAlternatives_size] at tail
  have offset : 352 - following.length = 196 := by decide +kernel
  rw [offset] at tail
  exact tail.symm

private theorem slot (j : Nat) :
    indexedCheck (196 + j) = following[j]?.map fun c => (c, 196 + j) := by
  rw [indexedCheck, ← List.getElem?_drop, suffix]

theorem registered : group.Registered := by
  change [196 + 0, 196 + 1, 196 + 2, 196 + 3].filterMap indexedCheck = group.entries
  simp only [List.filterMap_cons, List.filterMap_nil, slot]
  rfl

theorem independent : IgnoresRegex group.entries :=
  group.independent (fun _ _ _ => rfl)

end Spec.TypeScript.Full.ChoicePredicateCheck
