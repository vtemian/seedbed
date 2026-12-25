import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.ChoiceNamespaceCheck

def group : ChoiceGroup .namespace_check :=
  ⟨namespaceIssue, rfl,
    [(⟨"external_import", by decide⟩, 241),
     (⟨"reexport", by decide⟩, 242),
     (⟨"local_export", by decide⟩, 243),
     (⟨"assignment", by decide⟩, 244),
     (⟨"default", by decide⟩, 245),
     (⟨"nested", by decide⟩, 246),
     (⟨"script", by decide⟩, 247),
     (⟨"declaration", by decide⟩, 248)], by decide⟩

private def following : List SyntaxCheck :=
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

private theorem suffix : syntaxChecks.drop 241 = following := by
  have tail : following <:+ syntaxChecks := by
    simp only [syntaxChecks, following, List.append_assoc]
    repeat' first | exact ⟨[], rfl⟩ | apply List.suffix_append_of_suffix
  rw [List.suffix_iff_eq_drop, checkAlternatives_size] at tail
  have offset : 352 - following.length = 241 := by decide +kernel
  rw [offset] at tail
  exact tail.symm

private theorem slot (j : Nat) :
    indexedCheck (241 + j) = following[j]?.map fun c => (c, 241 + j) := by
  rw [indexedCheck, ← List.getElem?_drop, suffix]

theorem registered : group.Registered := by
  change [241 + 0, 241 + 1, 241 + 2, 241 + 3, 241 + 4, 241 + 5, 241 + 6, 241 + 7].filterMap indexedCheck = group.entries
  simp only [List.filterMap_cons, List.filterMap_nil, slot]
  rfl

theorem independent : IgnoresRegex group.entries :=
  group.independent (fun _ _ _ => rfl)

end Spec.TypeScript.Full.ChoiceNamespaceCheck
