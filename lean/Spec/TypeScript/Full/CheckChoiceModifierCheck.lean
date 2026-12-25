import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.ChoiceModifierCheck

def group : ChoiceGroup .modifier_check :=
  ⟨modifierCheckIssue, rfl,
    [(⟨"illegal", by decide⟩, 136),
     (⟨"duplicate", by decide⟩, 137),
     (⟨"visibility", by decide⟩, 138),
     (⟨"order", by decide⟩, 139),
     (⟨"conflict", by decide⟩, 140),
     (⟨"namespace_default", by decide⟩, 141),
     (⟨"abstract_owner", by decide⟩, 142),
     (⟨"private_visibility", by decide⟩, 143),
     (⟨"private_modifier", by decide⟩, 144),
     (⟨"async_owner", by decide⟩, 145),
     (⟨"async_ambient", by decide⟩, 146),
     (⟨"constructor", by decide⟩, 147),
     (⟨"parameter", by decide⟩, 148)], by decide⟩

private def following : List SyntaxCheck :=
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

private theorem suffix : syntaxChecks.drop 136 = following := by
  have tail : following <:+ syntaxChecks := by
    simp only [syntaxChecks, following, List.append_assoc]
    repeat' first | exact ⟨[], rfl⟩ | apply List.suffix_append_of_suffix
  rw [List.suffix_iff_eq_drop, checkAlternatives_size] at tail
  have offset : 352 - following.length = 136 := by decide +kernel
  rw [offset] at tail
  exact tail.symm

private theorem slot (j : Nat) :
    indexedCheck (136 + j) = following[j]?.map fun c => (c, 136 + j) := by
  rw [indexedCheck, ← List.getElem?_drop, suffix]

theorem registered : group.Registered := by
  change [136 + 0, 136 + 1, 136 + 2, 136 + 3, 136 + 4, 136 + 5, 136 + 6, 136 + 7, 136 + 8, 136 + 9, 136 + 10, 136 + 11, 136 + 12].filterMap indexedCheck = group.entries
  simp only [List.filterMap_cons, List.filterMap_nil, slot]
  rfl

theorem independent : IgnoresRegex group.entries :=
  group.independent (fun _ _ _ => rfl)

end Spec.TypeScript.Full.ChoiceModifierCheck
