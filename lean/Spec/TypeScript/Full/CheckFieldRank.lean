import Spec.TypeScript.Full.CheckFieldSteps
import Spec.TypeScript.Full.CheckSegments

namespace Spec.TypeScript.Full.Fields

def unassigned := fieldChecks[7]'(by decide)

theorem unassigned_index : syntaxChecks[131]? = some unassigned := by
  rw [← List.head?_drop]
  rfl

def segment : CheckSegment where
  entries := [(unassigned, 131)]
  closed := by
    simp only [List.map_cons, List.map_nil, List.filterMap_cons, indexedCheck, unassigned_index,
      Option.map_some, List.filterMap_nil]
  stable := by
    intro p mem
    rw [List.mem_singleton] at mem
    subst p
    intro env v issue
    rfl

end Spec.TypeScript.Full.Fields
