import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.ChoiceTypeOperatorCheck

def group : ChoiceGroup .type_operator_check :=
  ⟨typeOperatorIssue, rfl,
    [(⟨"readonly", by decide⟩, 209),
     (⟨"symbol", by decide⟩, 210),
     (⟨"binding", by decide⟩, 211),
     (⟨"variable", by decide⟩, 212),
     (⟨"constant", by decide⟩, 213),
     (⟨"class_property", by decide⟩, 214),
     (⟨"property", by decide⟩, 215),
     (⟨"placement", by decide⟩, 216)], by decide⟩

private def following : List SyntaxCheck :=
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

private theorem suffix : syntaxChecks.drop 209 = following := by
  have tail : following <:+ syntaxChecks := by
    simp only [syntaxChecks, following, List.append_assoc]
    repeat' first | exact ⟨[], rfl⟩ | apply List.suffix_append_of_suffix
  rw [List.suffix_iff_eq_drop, checkAlternatives_size] at tail
  have offset : 352 - following.length = 209 := by decide +kernel
  rw [offset] at tail
  exact tail.symm

private theorem slot (j : Nat) :
    indexedCheck (209 + j) = following[j]?.map fun c => (c, 209 + j) := by
  rw [indexedCheck, ← List.getElem?_drop, suffix]

theorem registered : group.Registered := by
  change [209 + 0, 209 + 1, 209 + 2, 209 + 3, 209 + 4, 209 + 5, 209 + 6, 209 + 7].filterMap indexedCheck = group.entries
  simp only [List.filterMap_cons, List.filterMap_nil, slot]
  rfl

theorem independent : IgnoresRegex group.entries :=
  group.independent (fun _ _ _ => rfl)

end Spec.TypeScript.Full.ChoiceTypeOperatorCheck
