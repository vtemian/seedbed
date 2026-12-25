import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.ChoiceReservedTypeName

def group : ChoiceGroup .reserved_type_name :=
  ⟨reservedDeclaration, rfl,
    [(⟨"class", by decide⟩, 180),
     (⟨"enum", by decide⟩, 181),
     (⟨"interface", by decide⟩, 182),
     (⟨"alias", by decide⟩, 183)], by decide⟩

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
  change [171 + 9, 171 + 10, 171 + 11, 171 + 12].filterMap indexedCheck = group.entries
  simp only [List.filterMap_cons, List.filterMap_nil, slot]
  rfl

theorem independent : IgnoresRegex group.entries :=
  group.independent (fun _ _ _ => rfl)

end Spec.TypeScript.Full.ChoiceReservedTypeName
