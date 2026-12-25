import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.ChoiceMemberModifier

def group : ChoiceGroup .member_modifier :=
  ⟨memberModifierIssue, rfl,
    [(⟨"constant", by decide⟩, 149),
     (⟨"readonly", by decide⟩, 150),
     (⟨"accessor", by decide⟩, 151),
     (⟨"abstract", by decide⟩, 152),
     (⟨"type_member", by decide⟩, 153),
     (⟨"class_member", by decide⟩, 154),
     (⟨"module_member", by decide⟩, 155)], by decide⟩

private def following : List SyntaxCheck :=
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

private theorem suffix : syntaxChecks.drop 149 = following := by
  have tail : following <:+ syntaxChecks := by
    simp only [syntaxChecks, following, List.append_assoc]
    repeat' first | exact ⟨[], rfl⟩ | apply List.suffix_append_of_suffix
  rw [List.suffix_iff_eq_drop, checkAlternatives_size] at tail
  have offset : 352 - following.length = 149 := by decide +kernel
  rw [offset] at tail
  exact tail.symm

private theorem slot (j : Nat) :
    indexedCheck (149 + j) = following[j]?.map fun c => (c, 149 + j) := by
  rw [indexedCheck, ← List.getElem?_drop, suffix]

theorem registered : group.Registered := by
  change [149 + 0, 149 + 1, 149 + 2, 149 + 3, 149 + 4, 149 + 5, 149 + 6].filterMap indexedCheck = group.entries
  simp only [List.filterMap_cons, List.filterMap_nil, slot]
  rfl

theorem independent : IgnoresRegex group.entries :=
  group.independent (fun _ _ _ => rfl)

end Spec.TypeScript.Full.ChoiceMemberModifier
