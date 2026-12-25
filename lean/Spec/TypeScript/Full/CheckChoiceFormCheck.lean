import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.ChoiceFormCheck

def group : ChoiceGroup .form_check :=
  ⟨formIssue, rfl,
    [(⟨"import_modifier", by decide⟩, 340),
     (⟨"assignment_modifier", by decide⟩, 341),
     (⟨"object_accessor", by decide⟩, 342),
     (⟨"type_accessor", by decide⟩, 343),
     (⟨"unblocked_type", by decide⟩, 344),
     (⟨"arrow_line_break", by decide⟩, 345),
     (⟨"empty_branch", by decide⟩, 346),
     (⟨"catch_initializer", by decide⟩, 347),
     (⟨"unnamed_class", by decide⟩, 348),
     (⟨"const_assertion", by decide⟩, 349),
     (⟨"private_property", by decide⟩, 350),
     (⟨"private_method", by decide⟩, 351)], by decide⟩

private def following : List SyntaxCheck :=
  formChecks

private theorem suffix : syntaxChecks.drop 340 = following := by
  have tail : following <:+ syntaxChecks := by
    simp only [syntaxChecks, following, List.append_assoc]
    repeat' first | exact ⟨[], rfl⟩ | apply List.suffix_append_of_suffix
  rw [List.suffix_iff_eq_drop, checkAlternatives_size] at tail
  have offset : 352 - following.length = 340 := by decide +kernel
  rw [offset] at tail
  exact tail.symm

private theorem slot (j : Nat) :
    indexedCheck (340 + j) = following[j]?.map fun c => (c, 340 + j) := by
  rw [indexedCheck, ← List.getElem?_drop, suffix]

theorem registered : group.Registered := by
  change [340 + 0, 340 + 1, 340 + 2, 340 + 3, 340 + 4, 340 + 5, 340 + 6, 340 + 7, 340 + 8, 340 + 9, 340 + 10, 340 + 11].filterMap indexedCheck = group.entries
  simp only [List.filterMap_cons, List.filterMap_nil, slot]
  rfl

theorem independent : IgnoresRegex group.entries :=
  group.independent (fun _ _ _ => rfl)

end Spec.TypeScript.Full.ChoiceFormCheck
