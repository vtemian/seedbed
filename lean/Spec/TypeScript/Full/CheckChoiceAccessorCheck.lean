import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.ChoiceAccessorCheck

def group : ChoiceGroup .accessor_check :=
  ⟨accessorIssue, rfl,
    [(⟨"type_parameters", by decide⟩, 92),
     (⟨"getter_arity", by decide⟩, 93),
     (⟨"setter_arity", by decide⟩, 94),
     (⟨"setter_return", by decide⟩, 95),
     (⟨"setter_rest", by decide⟩, 96),
     (⟨"setter_optional", by decide⟩, 97),
     (⟨"setter_default", by decide⟩, 98),
     (⟨"missing_body", by decide⟩, 99),
     (⟨"abstract_body", by decide⟩, 100),
     (⟨"constructor_name", by decide⟩, 101)], by decide⟩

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
  change [92 + 0, 92 + 1, 92 + 2, 92 + 3, 92 + 4, 92 + 5, 92 + 6, 92 + 7, 92 + 8, 92 + 9].filterMap indexedCheck = group.entries
  simp only [List.filterMap_cons, List.filterMap_nil, slot]
  rfl

theorem independent : IgnoresRegex group.entries :=
  group.independent (fun _ _ _ => rfl)

end Spec.TypeScript.Full.ChoiceAccessorCheck
