import Spec.TypeScript.Full.CheckWriteRun
import Spec.TypeScript.Full.CheckSegments

namespace Spec.TypeScript.Full.WriteCheck

def entries : RankedChecks :=
  [(invalid, 26), (optional, 27), (badUpdate, 28), (optionalUpdate, 29)]

theorem invalid_index : syntaxChecks[26]? = some invalid := by
  rw [← List.head?_drop]
  rfl

theorem optional_index : syntaxChecks[27]? = some optional := by
  rw [← List.head?_drop]
  rfl

theorem badUpdate_index : syntaxChecks[28]? = some badUpdate := by
  rw [← List.head?_drop]
  rfl

theorem optionalUpdate_index : syntaxChecks[29]? = some optionalUpdate := by
  rw [← List.head?_drop]
  rfl

def segment : CheckSegment where
  entries := entries
  closed := by
    simp only [entries, List.map_cons, List.map_nil, List.filterMap_cons, indexedCheck,
      invalid_index, optional_index, badUpdate_index, optionalUpdate_index,
      Option.map_some, List.filterMap_nil]
  stable := by
    intro p mem
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> intro env v issue <;> rfl

end Spec.TypeScript.Full.WriteCheck
