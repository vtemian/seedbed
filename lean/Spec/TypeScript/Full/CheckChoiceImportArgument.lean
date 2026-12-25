import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.ChoiceImportArgument

def group : ChoiceGroup .import_argument :=
  ⟨importArgumentIssue, rfl,
    [(⟨"module", by decide⟩, 257),
     (⟨"type", by decide⟩, 258),
     (⟨"call_type", by decide⟩, 259),
     (⟨"arity", by decide⟩, 260),
     (⟨"spread", by decide⟩, 261)], by decide⟩

private def following : List SyntaxCheck :=
  importArgumentChecks ++
    attributeChecks ++
    regexChecks ++
    variableChecks ++
    localChecks ++
    dialectChecks ++
    dynamicNameChecks ++
    formChecks

private theorem suffix : syntaxChecks.drop 257 = following := by
  have tail : following <:+ syntaxChecks := by
    simp only [syntaxChecks, following, List.append_assoc]
    repeat' first | exact ⟨[], rfl⟩ | apply List.suffix_append_of_suffix
  rw [List.suffix_iff_eq_drop, checkAlternatives_size] at tail
  have offset : 352 - following.length = 257 := by decide +kernel
  rw [offset] at tail
  exact tail.symm

private theorem slot (j : Nat) :
    indexedCheck (257 + j) = following[j]?.map fun c => (c, 257 + j) := by
  rw [indexedCheck, ← List.getElem?_drop, suffix]

theorem registered : group.Registered := by
  change [257 + 0, 257 + 1, 257 + 2, 257 + 3, 257 + 4].filterMap indexedCheck = group.entries
  simp only [List.filterMap_cons, List.filterMap_nil, slot]
  rfl

theorem independent : IgnoresRegex group.entries :=
  group.independent (fun _ _ _ => rfl)

end Spec.TypeScript.Full.ChoiceImportArgument
