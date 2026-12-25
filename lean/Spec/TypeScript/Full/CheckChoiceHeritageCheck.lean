import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.ChoiceHeritageCheck

def group : ChoiceGroup .heritage_check :=
  ⟨heritageIssue, rfl,
    [(⟨"repeat_extends", by decide⟩, 112),
     (⟨"late_extends", by decide⟩, 113),
     (⟨"repeat_implements", by decide⟩, 114),
     (⟨"interface_implements", by decide⟩, 115),
     (⟨"multiple_bases", by decide⟩, 116),
     (⟨"empty", by decide⟩, 117),
     (⟨"trailing_comma", by decide⟩, 118),
     (⟨"implements_name", by decide⟩, 119),
     (⟨"extends_name", by decide⟩, 120),
     (⟨"invalid_import", by decide⟩, 121)], by decide⟩

private def following : List SyntaxCheck :=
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

private theorem suffix : syntaxChecks.drop 112 = following := by
  have tail : following <:+ syntaxChecks := by
    simp only [syntaxChecks, following, List.append_assoc]
    repeat' first | exact ⟨[], rfl⟩ | apply List.suffix_append_of_suffix
  rw [List.suffix_iff_eq_drop, checkAlternatives_size] at tail
  have offset : 352 - following.length = 112 := by decide +kernel
  rw [offset] at tail
  exact tail.symm

private theorem slot (j : Nat) :
    indexedCheck (112 + j) = following[j]?.map fun c => (c, 112 + j) := by
  rw [indexedCheck, ← List.getElem?_drop, suffix]

theorem registered : group.Registered := by
  change [112 + 0, 112 + 1, 112 + 2, 112 + 3, 112 + 4, 112 + 5, 112 + 6, 112 + 7, 112 + 8, 112 + 9].filterMap indexedCheck = group.entries
  simp only [List.filterMap_cons, List.filterMap_nil, slot]
  rfl

theorem independent : IgnoresRegex group.entries :=
  group.independent (fun _ _ _ => rfl)

end Spec.TypeScript.Full.ChoiceHeritageCheck
