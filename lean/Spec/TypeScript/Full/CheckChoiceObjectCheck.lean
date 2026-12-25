import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.ChoiceObjectCheck

def group : ChoiceGroup .object_check :=
  ⟨duplicateIssue, rfl,
    [(⟨"duplicate_data", by decide⟩, 57),
     (⟨"duplicate_method", by decide⟩, 58),
     (⟨"duplicate_accessor", by decide⟩, 59),
     (⟨"conflict", by decide⟩, 60)], by decide⟩

private def following : List SyntaxCheck :=
  objectChecks ++
    resourceChecks ++
    parameterChecks ++
    receiverChecks ++
    suspensionChecks ++
    accessorChecks ++
    methodChecks ++
    heritageChecks ++
    privateChecks ++
    fieldChecks ++
    decoratorChecks ++
    modifierChecks ++
    memberChecks ++
    classPairChecks ++
    overloadChecks ++
    genericChecks ++
    angleListChecks ++
    tupleChecks ++
    typeContextChecks ++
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

private theorem suffix : syntaxChecks.drop 56 = following := by
  have tail : following <:+ syntaxChecks := by
    simp only [syntaxChecks, following, List.append_assoc]
    repeat' first | exact ⟨[], rfl⟩ | apply List.suffix_append_of_suffix
  rw [List.suffix_iff_eq_drop, checkAlternatives_size] at tail
  have offset : 352 - following.length = 56 := by decide +kernel
  rw [offset] at tail
  exact tail.symm

private theorem slot (j : Nat) :
    indexedCheck (56 + j) = following[j]?.map fun c => (c, 56 + j) := by
  rw [indexedCheck, ← List.getElem?_drop, suffix]

theorem registered : group.Registered := by
  change [56 + 1, 56 + 2, 56 + 3, 56 + 4].filterMap indexedCheck = group.entries
  simp only [List.filterMap_cons, List.filterMap_nil, slot]
  rfl

theorem independent : IgnoresRegex group.entries :=
  group.independent (fun _ _ _ => rfl)

end Spec.TypeScript.Full.ChoiceObjectCheck
