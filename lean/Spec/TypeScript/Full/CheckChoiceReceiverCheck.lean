import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.ChoiceReceiverCheck

def group : ChoiceGroup .receiver_check :=
  ⟨receiverIssue, rfl,
    [(⟨"placement", by decide⟩, 78),
     (⟨"constructor", by decide⟩, 79),
     (⟨"arrow", by decide⟩, 80),
     (⟨"accessor", by decide⟩, 81)], by decide⟩

private def following : List SyntaxCheck :=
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

private theorem suffix : syntaxChecks.drop 78 = following := by
  have tail : following <:+ syntaxChecks := by
    simp only [syntaxChecks, following, List.append_assoc]
    repeat' first | exact ⟨[], rfl⟩ | apply List.suffix_append_of_suffix
  rw [List.suffix_iff_eq_drop, checkAlternatives_size] at tail
  have offset : 352 - following.length = 78 := by decide +kernel
  rw [offset] at tail
  exact tail.symm

private theorem slot (j : Nat) :
    indexedCheck (78 + j) = following[j]?.map fun c => (c, 78 + j) := by
  rw [indexedCheck, ← List.getElem?_drop, suffix]

theorem registered : group.Registered := by
  change [78 + 0, 78 + 1, 78 + 2, 78 + 3].filterMap indexedCheck = group.entries
  simp only [List.filterMap_cons, List.filterMap_nil, slot]
  rfl

theorem independent : IgnoresRegex group.entries :=
  group.independent (fun _ _ _ => rfl)

end Spec.TypeScript.Full.ChoiceReceiverCheck
