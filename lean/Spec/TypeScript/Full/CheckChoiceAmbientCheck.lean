import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.ChoiceAmbientCheck

def group : ChoiceGroup .ambient_check :=
  ⟨ambientIssue, rfl,
    [(⟨"declare", by decide⟩, 224),
     (⟨"implementation", by decide⟩, 225),
     (⟨"statement", by decide⟩, 226),
     (⟨"initializer", by decide⟩, 227),
     (⟨"constant", by decide⟩, 228),
     (⟨"redundant", by decide⟩, 229),
     (⟨"assignment", by decide⟩, 230)], by decide⟩

private def following : List SyntaxCheck :=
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

private theorem suffix : syntaxChecks.drop 224 = following := by
  have tail : following <:+ syntaxChecks := by
    simp only [syntaxChecks, following, List.append_assoc]
    repeat' first | exact ⟨[], rfl⟩ | apply List.suffix_append_of_suffix
  rw [List.suffix_iff_eq_drop, checkAlternatives_size] at tail
  have offset : 352 - following.length = 224 := by decide +kernel
  rw [offset] at tail
  exact tail.symm

private theorem slot (j : Nat) :
    indexedCheck (224 + j) = following[j]?.map fun c => (c, 224 + j) := by
  rw [indexedCheck, ← List.getElem?_drop, suffix]

theorem registered : group.Registered := by
  change [224 + 0, 224 + 1, 224 + 2, 224 + 3, 224 + 4, 224 + 5, 224 + 6].filterMap indexedCheck = group.entries
  simp only [List.filterMap_cons, List.filterMap_nil, slot]
  rfl

theorem independent : IgnoresRegex group.entries :=
  group.independent (fun _ _ _ => rfl)

end Spec.TypeScript.Full.ChoiceAmbientCheck
