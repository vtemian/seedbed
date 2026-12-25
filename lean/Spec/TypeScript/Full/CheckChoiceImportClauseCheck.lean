import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.ChoiceImportClauseCheck

def group : ChoiceGroup .import_clause_check :=
  ⟨importClauseIssue, rfl,
    [(⟨"type_default", by decide⟩, 249),
     (⟨"defer_default", by decide⟩, 250),
     (⟨"defer_named", by decide⟩, 251),
     (⟨"type_import", by decide⟩, 252),
     (⟨"type_export", by decide⟩, 253),
     (⟨"type_alias", by decide⟩, 254),
     (⟨"string_export", by decide⟩, 255),
     (⟨"declare", by decide⟩, 256)], by decide⟩

private def following : List SyntaxCheck :=
  importClauseChecks ++
    importArgumentChecks ++
    attributeChecks ++
    regexChecks ++
    variableChecks ++
    localChecks ++
    dialectChecks ++
    dynamicNameChecks ++
    formChecks

private theorem suffix : syntaxChecks.drop 249 = following := by
  have tail : following <:+ syntaxChecks := by
    simp only [syntaxChecks, following, List.append_assoc]
    repeat' first | exact ⟨[], rfl⟩ | apply List.suffix_append_of_suffix
  rw [List.suffix_iff_eq_drop, checkAlternatives_size] at tail
  have offset : 352 - following.length = 249 := by decide +kernel
  rw [offset] at tail
  exact tail.symm

private theorem slot (j : Nat) :
    indexedCheck (249 + j) = following[j]?.map fun c => (c, 249 + j) := by
  rw [indexedCheck, ← List.getElem?_drop, suffix]

theorem registered : group.Registered := by
  change [249 + 0, 249 + 1, 249 + 2, 249 + 3, 249 + 4, 249 + 5, 249 + 6, 249 + 7].filterMap indexedCheck = group.entries
  simp only [List.filterMap_cons, List.filterMap_nil, slot]
  rfl

theorem independent : IgnoresRegex group.entries :=
  group.independent (fun _ _ _ => rfl)

end Spec.TypeScript.Full.ChoiceImportClauseCheck
