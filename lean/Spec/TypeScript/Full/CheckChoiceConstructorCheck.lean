import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.ChoiceConstructorCheck

def group : ChoiceGroup .constructor_check :=
  ⟨constructorIssue, rfl,
    [(⟨"type_parameters", by decide⟩, 102),
     (⟨"return_type", by decide⟩, 103)], by decide⟩

private def following : List SyntaxCheck :=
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

private theorem suffix : syntaxChecks.drop 92 = following := by
  have tail : following <:+ syntaxChecks := by
    simp only [syntaxChecks, following, List.append_assoc]
    repeat' first | exact ⟨[], rfl⟩ | apply List.suffix_append_of_suffix
  rw [List.suffix_iff_eq_drop, checkAlternatives_size] at tail
  have offset : 352 - following.length = 92 := by decide +kernel
  rw [offset] at tail
  exact tail.symm

private theorem slot (j : Nat) :
    indexedCheck (92 + j) = following[j]?.map fun c => (c, 92 + j) := by
  rw [indexedCheck, ← List.getElem?_drop, suffix]

theorem registered : group.Registered := by
  change [92 + 10, 92 + 11].filterMap indexedCheck = group.entries
  simp only [List.filterMap_cons, List.filterMap_nil, slot]
  rfl

theorem independent : IgnoresRegex group.entries :=
  group.independent (fun _ _ _ => rfl)

end Spec.TypeScript.Full.ChoiceConstructorCheck
