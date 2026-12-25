import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.ChoiceFieldCheck

def group : ChoiceGroup .field_check :=
  ⟨fieldProblem, rfl,
    [(⟨"constructor_name", by decide⟩, 124),
     (⟨"optional_accessor", by decide⟩, 125),
     (⟨"interface_initializer", by decide⟩, 126),
     (⟨"type_initializer", by decide⟩, 127),
     (⟨"definite_initializer", by decide⟩, 128),
     (⟨"definite_type", by decide⟩, 129),
     (⟨"definite_context", by decide⟩, 130)], by decide⟩

private def following : List SyntaxCheck :=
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

private theorem suffix : syntaxChecks.drop 124 = following := by
  have tail : following <:+ syntaxChecks := by
    simp only [syntaxChecks, following, List.append_assoc]
    repeat' first | exact ⟨[], rfl⟩ | apply List.suffix_append_of_suffix
  rw [List.suffix_iff_eq_drop, checkAlternatives_size] at tail
  have offset : 352 - following.length = 124 := by decide +kernel
  rw [offset] at tail
  exact tail.symm

private theorem slot (j : Nat) :
    indexedCheck (124 + j) = following[j]?.map fun c => (c, 124 + j) := by
  rw [indexedCheck, ← List.getElem?_drop, suffix]

theorem registered : group.Registered := by
  change [124 + 0, 124 + 1, 124 + 2, 124 + 3, 124 + 4, 124 + 5, 124 + 6].filterMap indexedCheck = group.entries
  simp only [List.filterMap_cons, List.filterMap_nil, slot]
  rfl

theorem independent : IgnoresRegex group.entries :=
  group.independent (fun _ _ _ => rfl)

end Spec.TypeScript.Full.ChoiceFieldCheck
