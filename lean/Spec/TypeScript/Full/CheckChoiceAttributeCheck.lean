import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.ChoiceAttributeCheck

def group : ChoiceGroup .attribute_check :=
  ⟨attributeIssue, rfl,
    [(⟨"string", by decide⟩, 262),
     (⟨"count", by decide⟩, 263),
     (⟨"key", by decide⟩, 264),
     (⟨"mode", by decide⟩, 265),
     (⟨"type_only", by decide⟩, 266),
     (⟨"value_only", by decide⟩, 267),
     (⟨"obsolete", by decide⟩, 268)], by decide⟩

private def following : List SyntaxCheck :=
  attributeChecks ++
    regexChecks ++
    variableChecks ++
    localChecks ++
    dialectChecks ++
    dynamicNameChecks ++
    formChecks

private theorem suffix : syntaxChecks.drop 262 = following := by
  have tail : following <:+ syntaxChecks := by
    simp only [syntaxChecks, following, List.append_assoc]
    repeat' first | exact ⟨[], rfl⟩ | apply List.suffix_append_of_suffix
  rw [List.suffix_iff_eq_drop, checkAlternatives_size] at tail
  have offset : 352 - following.length = 262 := by decide +kernel
  rw [offset] at tail
  exact tail.symm

private theorem slot (j : Nat) :
    indexedCheck (262 + j) = following[j]?.map fun c => (c, 262 + j) := by
  rw [indexedCheck, ← List.getElem?_drop, suffix]

theorem registered : group.Registered := by
  change [262 + 0, 262 + 1, 262 + 2, 262 + 3, 262 + 4, 262 + 5, 262 + 6].filterMap indexedCheck = group.entries
  simp only [List.filterMap_cons, List.filterMap_nil, slot]
  rfl

theorem independent : IgnoresRegex group.entries :=
  group.independent (fun _ _ _ => rfl)

end Spec.TypeScript.Full.ChoiceAttributeCheck
