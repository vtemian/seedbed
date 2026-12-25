import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.ChoiceAmbientModuleCheck

def group : ChoiceGroup .ambient_module_check :=
  ⟨ambientModuleIssue, rfl,
    [(⟨"quoted", by decide⟩, 231),
     (⟨"global", by decide⟩, 232),
     (⟨"augmentation", by decide⟩, 233),
     (⟨"relative", by decide⟩, 234),
     (⟨"nested", by decide⟩, 235),
     (⟨"exported", by decide⟩, 236),
     (⟨"pattern", by decide⟩, 237),
     (⟨"relative_reference", by decide⟩, 238),
     (⟨"augmentation_import", by decide⟩, 239),
     (⟨"augmentation_export", by decide⟩, 240)], by decide⟩

private def following : List SyntaxCheck :=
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

private theorem suffix : syntaxChecks.drop 231 = following := by
  have tail : following <:+ syntaxChecks := by
    simp only [syntaxChecks, following, List.append_assoc]
    repeat' first | exact ⟨[], rfl⟩ | apply List.suffix_append_of_suffix
  rw [List.suffix_iff_eq_drop, checkAlternatives_size] at tail
  have offset : 352 - following.length = 231 := by decide +kernel
  rw [offset] at tail
  exact tail.symm

private theorem slot (j : Nat) :
    indexedCheck (231 + j) = following[j]?.map fun c => (c, 231 + j) := by
  rw [indexedCheck, ← List.getElem?_drop, suffix]

theorem registered : group.Registered := by
  change [231 + 0, 231 + 1, 231 + 2, 231 + 3, 231 + 4, 231 + 5, 231 + 6, 231 + 7, 231 + 8, 231 + 9].filterMap indexedCheck = group.entries
  simp only [List.filterMap_cons, List.filterMap_nil, slot]
  rfl

theorem independent : IgnoresRegex group.entries :=
  group.independent (fun _ _ _ => rfl)

end Spec.TypeScript.Full.ChoiceAmbientModuleCheck
