import Spec.TypeScript.Full.CheckSuspensionRun
import Spec.TypeScript.Full.CheckSegments

namespace Spec.TypeScript.Full.SuspensionCheck

def entries : RankedChecks :=
  [(context, 86), (inStatic, 87), (script, 88), (yielded, 89), (defaultAwait, 90),
   (defaultYield, 91)]

theorem context_index : syntaxChecks[86]? = some context := by
  rw [← List.head?_drop]
  rfl

theorem static_index : syntaxChecks[87]? = some inStatic := by
  rw [← List.head?_drop]
  rfl

theorem script_index : syntaxChecks[88]? = some script := by
  rw [← List.head?_drop]
  rfl

theorem yielded_index : syntaxChecks[89]? = some yielded := by
  rw [← List.head?_drop]
  rfl

theorem default_await_index : syntaxChecks[90]? = some defaultAwait := by
  rw [← List.head?_drop]
  rfl

theorem default_yield_index : syntaxChecks[91]? = some defaultYield := by
  rw [← List.head?_drop]
  rfl

def segment : CheckSegment where
  entries := entries
  closed := by
    simp only [entries, List.map_cons, List.map_nil, List.filterMap_cons, indexedCheck,
      context_index, static_index, script_index, yielded_index, default_await_index,
      default_yield_index, Option.map_some, List.filterMap_nil]
  stable := by
    intro p mem
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> intro env v issue <;> rfl

end Spec.TypeScript.Full.SuspensionCheck
