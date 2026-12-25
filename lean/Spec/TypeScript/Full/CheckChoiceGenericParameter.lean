import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.ChoiceGenericParameter

def group : ChoiceGroup .generic_parameter :=
  ⟨genericIssue, rfl,
    [(⟨"required", by decide⟩, 171),
     (⟨"constraint", by decide⟩, 172),
     (⟨"reserved", by decide⟩, 173),
     (⟨"duplicate", by decide⟩, 174),
     (⟨"modifier", by decide⟩, 175),
     (⟨"variance", by decide⟩, 176),
     (⟨"constant", by decide⟩, 177),
     (⟨"repeated", by decide⟩, 178),
     (⟨"order", by decide⟩, 179)], by decide⟩

private def following : List SyntaxCheck :=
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

private theorem suffix : syntaxChecks.drop 171 = following := by
  have tail : following <:+ syntaxChecks := by
    simp only [syntaxChecks, following, List.append_assoc]
    repeat' first | exact ⟨[], rfl⟩ | apply List.suffix_append_of_suffix
  rw [List.suffix_iff_eq_drop, checkAlternatives_size] at tail
  have offset : 352 - following.length = 171 := by decide +kernel
  rw [offset] at tail
  exact tail.symm

private theorem slot (j : Nat) :
    indexedCheck (171 + j) = following[j]?.map fun c => (c, 171 + j) := by
  rw [indexedCheck, ← List.getElem?_drop, suffix]

theorem registered : group.Registered := by
  change [171 + 0, 171 + 1, 171 + 2, 171 + 3, 171 + 4, 171 + 5, 171 + 6, 171 + 7, 171 + 8].filterMap indexedCheck = group.entries
  simp only [List.filterMap_cons, List.filterMap_nil, slot]
  rfl

theorem independent : IgnoresRegex group.entries :=
  group.independent (fun _ _ _ => rfl)

end Spec.TypeScript.Full.ChoiceGenericParameter
