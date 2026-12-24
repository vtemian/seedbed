import Spec.TypeScript.Full.CheckPrivateNameRun
import Spec.TypeScript.Full.CheckSuperRun
import Spec.TypeScript.Full.CheckSegments

namespace Spec.TypeScript.Full.ContextCheck

def entries : RankedChecks :=
  [(MetaCheck.wrong, 36), (MetaCheck.defer, 37), (MetaCheck.context, 38),
   (PrivateCheck.reserved, 39), (PrivateCheck.outside, 40), (PrivateCheck.misplaced, 41),
   (SuperCheck.computed, 42), (SuperCheck.call, 43), (SuperCheck.member, 44), (SuperCheck.base, 45)]

theorem wrong_index : syntaxChecks[36]? = some MetaCheck.wrong := by
  rw [← List.head?_drop]
  rfl

theorem defer_index : syntaxChecks[37]? = some MetaCheck.defer := by
  rw [← List.head?_drop]
  rfl

theorem context_index : syntaxChecks[38]? = some MetaCheck.context := by
  rw [← List.head?_drop]
  rfl

theorem reserved_index : syntaxChecks[39]? = some PrivateCheck.reserved := by
  rw [← List.head?_drop]
  rfl

theorem outside_index : syntaxChecks[40]? = some PrivateCheck.outside := by
  rw [← List.head?_drop]
  rfl

theorem misplaced_index : syntaxChecks[41]? = some PrivateCheck.misplaced := by
  rw [← List.head?_drop]
  rfl

theorem computed_index : syntaxChecks[42]? = some SuperCheck.computed := by
  rw [← List.head?_drop]
  rfl

theorem call_index : syntaxChecks[43]? = some SuperCheck.call := by
  rw [← List.head?_drop]
  rfl

theorem member_index : syntaxChecks[44]? = some SuperCheck.member := by
  rw [← List.head?_drop]
  rfl

theorem base_index : syntaxChecks[45]? = some SuperCheck.base := by
  rw [← List.head?_drop]
  rfl

def segment : CheckSegment where
  entries := entries
  closed := by
    simp only [entries, List.map_cons, List.map_nil, List.filterMap_cons, indexedCheck,
      wrong_index, defer_index, context_index, reserved_index, outside_index, misplaced_index,
      computed_index, call_index, member_index, base_index, Option.map_some, List.filterMap_nil]
  stable := by
    intro p mem
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      intro env v issue <;> rfl

end Spec.TypeScript.Full.ContextCheck
