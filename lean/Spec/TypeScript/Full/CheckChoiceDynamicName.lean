import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.ChoiceDynamicName

def group : ChoiceGroup .dynamic_name :=
  ⟨dynamicNameIssue, rfl,
    [(⟨"enum_member", by decide⟩, 334),
     (⟨"class_field", by decide⟩, 335),
     (⟨"interface_member", by decide⟩, 336),
     (⟨"type_member", by decide⟩, 337),
     (⟨"ambient_method", by decide⟩, 338),
     (⟨"overload", by decide⟩, 339)], by decide⟩

private def following : List SyntaxCheck :=
  dynamicNameChecks ++
    formChecks

private theorem suffix : syntaxChecks.drop 334 = following := by
  have tail : following <:+ syntaxChecks := by
    simp only [syntaxChecks, following, List.append_assoc]
    repeat' first | exact ⟨[], rfl⟩ | apply List.suffix_append_of_suffix
  rw [List.suffix_iff_eq_drop, checkAlternatives_size] at tail
  have offset : 352 - following.length = 334 := by decide +kernel
  rw [offset] at tail
  exact tail.symm

private theorem slot (j : Nat) :
    indexedCheck (334 + j) = following[j]?.map fun c => (c, 334 + j) := by
  rw [indexedCheck, ← List.getElem?_drop, suffix]

theorem registered : group.Registered := by
  change [334 + 0, 334 + 1, 334 + 2, 334 + 3, 334 + 4, 334 + 5].filterMap indexedCheck = group.entries
  simp only [List.filterMap_cons, List.filterMap_nil, slot]
  rfl

theorem independent : IgnoresRegex group.entries :=
  group.independent (fun _ _ _ => rfl)

end Spec.TypeScript.Full.ChoiceDynamicName
