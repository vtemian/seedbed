import Spec.TypeScript.Full.CheckPattern
import Spec.TypeScript.Full.CheckSegments

namespace Spec.TypeScript.Full.PatternCheck

def restLast := patternChecks[0]'(by decide)
def restTrailing := patternChecks[1]'(by decide)
def renamed := patternChecks[2]'(by decide)
def restInitializer := patternChecks[3]'(by decide)
def lastArray := patternChecks[4]'(by decide)
def lastObject := patternChecks[5]'(by decide)
def spreadInitializer := patternChecks[6]'(by decide)
def nested := patternChecks[7]'(by decide)
def target := patternChecks[8]'(by decide)
def optional := patternChecks[9]'(by decide)

def entries : RankedChecks :=
  [(restLast, 46), (restTrailing, 47), (renamed, 48), (restInitializer, 49), (lastArray, 50),
   (lastObject, 51), (spreadInitializer, 52), (nested, 53), (target, 54), (optional, 55)]

theorem rest_last_index : syntaxChecks[46]? = some restLast := by
  rw [← List.head?_drop]
  rfl

theorem rest_trailing_index : syntaxChecks[47]? = some restTrailing := by
  rw [← List.head?_drop]
  rfl

theorem renamed_index : syntaxChecks[48]? = some renamed := by
  rw [← List.head?_drop]
  rfl

theorem rest_initializer_index : syntaxChecks[49]? = some restInitializer := by
  rw [← List.head?_drop]
  rfl

theorem last_array_index : syntaxChecks[50]? = some lastArray := by
  rw [← List.head?_drop]
  rfl

theorem last_object_index : syntaxChecks[51]? = some lastObject := by
  rw [← List.head?_drop]
  rfl

theorem spread_initializer_index : syntaxChecks[52]? = some spreadInitializer := by
  rw [← List.head?_drop]
  rfl

theorem nested_index : syntaxChecks[53]? = some nested := by
  rw [← List.head?_drop]
  rfl

theorem target_index : syntaxChecks[54]? = some target := by
  rw [← List.head?_drop]
  rfl

theorem optional_index : syntaxChecks[55]? = some optional := by
  rw [← List.head?_drop]
  rfl

def segment : CheckSegment where
  entries := entries
  closed := by
    simp only [entries, List.map_cons, List.map_nil, List.filterMap_cons, indexedCheck,
      rest_last_index, rest_trailing_index, renamed_index, rest_initializer_index,
      last_array_index, last_object_index, spread_initializer_index, nested_index, target_index,
      optional_index, Option.map_some, List.filterMap_nil]
  stable := by
    intro p mem
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      intro env v issue <;> rfl

end Spec.TypeScript.Full.PatternCheck
