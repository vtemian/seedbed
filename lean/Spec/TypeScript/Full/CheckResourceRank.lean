import Spec.TypeScript.Full.CheckResource
import Spec.TypeScript.Full.CheckSegments

namespace Spec.TypeScript.Full.ResourceCheck

def blockless := resourceChecks[0]'(by decide)
def modified := resourceChecks[1]'(by decide)
def awaiting := resourceChecks[2]'(by decide)
def staticUsing := resourceChecks[3]'(by decide)

def entries : RankedChecks :=
  [(blockless, 66), (modified, 67), (awaiting, 68), (staticUsing, 69)]

theorem blockless_index : syntaxChecks[66]? = some blockless := by
  rw [← List.head?_drop]
  rfl

theorem modified_index : syntaxChecks[67]? = some modified := by
  rw [← List.head?_drop]
  rfl

theorem awaiting_index : syntaxChecks[68]? = some awaiting := by
  rw [← List.head?_drop]
  rfl

theorem static_using_index : syntaxChecks[69]? = some staticUsing := by
  rw [← List.head?_drop]
  rfl

def segment : CheckSegment where
  entries := entries
  closed := by
    simp only [entries, List.map_cons, List.map_nil, List.filterMap_cons, indexedCheck,
      blockless_index, modified_index, awaiting_index, static_using_index, Option.map_some,
      List.filterMap_nil]
  stable := by
    intro p mem
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;>
      intro env v issue <;> rfl

end Spec.TypeScript.Full.ResourceCheck
