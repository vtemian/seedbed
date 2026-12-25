import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.ChoiceParameterCheck

def group : ChoiceGroup .parameter_check :=
  ⟨parameterIssue, rfl,
    [(⟨"rest_last", by decide⟩, 70),
     (⟨"rest_comma", by decide⟩, 71),
     (⟨"rest_optional", by decide⟩, 72),
     (⟨"rest_initializer", by decide⟩, 73),
     (⟨"optional_initializer", by decide⟩, 74),
     (⟨"required_after_optional", by decide⟩, 75),
     (⟨"binding_optional", by decide⟩, 76),
     (⟨"bodyless_default", by decide⟩, 77)], by decide⟩

private def following : List SyntaxCheck :=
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

private theorem suffix : syntaxChecks.drop 70 = following := by
  have tail : following <:+ syntaxChecks := by
    simp only [syntaxChecks, following, List.append_assoc]
    repeat' first | exact ⟨[], rfl⟩ | apply List.suffix_append_of_suffix
  rw [List.suffix_iff_eq_drop, checkAlternatives_size] at tail
  have offset : 352 - following.length = 70 := by decide +kernel
  rw [offset] at tail
  exact tail.symm

private theorem slot (j : Nat) :
    indexedCheck (70 + j) = following[j]?.map fun c => (c, 70 + j) := by
  rw [indexedCheck, ← List.getElem?_drop, suffix]

theorem registered : group.Registered := by
  change [70 + 0, 70 + 1, 70 + 2, 70 + 3, 70 + 4, 70 + 5, 70 + 6, 70 + 7].filterMap indexedCheck = group.entries
  simp only [List.filterMap_cons, List.filterMap_nil, slot]
  rfl

theorem independent : IgnoresRegex group.entries :=
  group.independent (fun _ _ _ => rfl)

end Spec.TypeScript.Full.ChoiceParameterCheck
