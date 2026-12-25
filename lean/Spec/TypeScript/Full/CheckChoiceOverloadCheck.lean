import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.ChoiceOverloadCheck

def group : ChoiceGroup .overload_check :=
  ⟨overloadIssue, rfl,
    [(⟨"visibility", by decide⟩, 159),
     (⟨"optional", by decide⟩, 160),
     (⟨"abstract", by decide⟩, 161),
     (⟨"static", by decide⟩, 162),
     (⟨"name", by decide⟩, 163),
     (⟨"constructor", by decide⟩, 164),
     (⟨"missing", by decide⟩, 165),
     (⟨"consecutive", by decide⟩, 166),
     (⟨"multiple_constructors", by decide⟩, 167),
     (⟨"multiple_functions", by decide⟩, 168),
     (⟨"export", by decide⟩, 169),
     (⟨"ambient", by decide⟩, 170)], by decide⟩

private def following : List SyntaxCheck :=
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

private theorem suffix : syntaxChecks.drop 159 = following := by
  have tail : following <:+ syntaxChecks := by
    simp only [syntaxChecks, following, List.append_assoc]
    repeat' first | exact ⟨[], rfl⟩ | apply List.suffix_append_of_suffix
  rw [List.suffix_iff_eq_drop, checkAlternatives_size] at tail
  have offset : 352 - following.length = 159 := by decide +kernel
  rw [offset] at tail
  exact tail.symm

private theorem slot (j : Nat) :
    indexedCheck (159 + j) = following[j]?.map fun c => (c, 159 + j) := by
  rw [indexedCheck, ← List.getElem?_drop, suffix]

theorem registered : group.Registered := by
  change [159 + 0, 159 + 1, 159 + 2, 159 + 3, 159 + 4, 159 + 5, 159 + 6, 159 + 7, 159 + 8, 159 + 9, 159 + 10, 159 + 11].filterMap indexedCheck = group.entries
  simp only [List.filterMap_cons, List.filterMap_nil, slot]
  rfl

theorem independent : IgnoresRegex group.entries :=
  group.independent (fun _ _ _ => rfl)

end Spec.TypeScript.Full.ChoiceOverloadCheck
