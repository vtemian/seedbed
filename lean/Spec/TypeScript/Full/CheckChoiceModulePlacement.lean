import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.ChoiceModulePlacement

def group : ChoiceGroup .module_placement :=
  ⟨placementIssue, rfl,
    [(⟨"import", by decide⟩, 217),
     (⟨"export", by decide⟩, 218),
     (⟨"assignment", by decide⟩, 219),
     (⟨"default", by decide⟩, 220),
     (⟨"namespace", by decide⟩, 221),
     (⟨"module", by decide⟩, 222),
     (⟨"keyword", by decide⟩, 223)], by decide⟩

private def following : List SyntaxCheck :=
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

private theorem suffix : syntaxChecks.drop 217 = following := by
  have tail : following <:+ syntaxChecks := by
    simp only [syntaxChecks, following, List.append_assoc]
    repeat' first | exact ⟨[], rfl⟩ | apply List.suffix_append_of_suffix
  rw [List.suffix_iff_eq_drop, checkAlternatives_size] at tail
  have offset : 352 - following.length = 217 := by decide +kernel
  rw [offset] at tail
  exact tail.symm

private theorem slot (j : Nat) :
    indexedCheck (217 + j) = following[j]?.map fun c => (c, 217 + j) := by
  rw [indexedCheck, ← List.getElem?_drop, suffix]

theorem registered : group.Registered := by
  change [217 + 0, 217 + 1, 217 + 2, 217 + 3, 217 + 4, 217 + 5, 217 + 6].filterMap indexedCheck = group.entries
  simp only [List.filterMap_cons, List.filterMap_nil, slot]
  rfl

theorem independent : IgnoresRegex group.entries :=
  group.independent (fun _ _ _ => rfl)

end Spec.TypeScript.Full.ChoiceModulePlacement
