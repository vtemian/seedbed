import Spec.TypeScript.Full.CheckVariable
import Spec.TypeScript.Full.CheckSegments

namespace Spec.TypeScript.Full.VariableCheck

def empty := variableChecks[0]'(by decide)
def trailing := variableChecks[1]'(by decide)
def resourceIn := variableChecks[2]'(by decide)
def ambientUsing := variableChecks[3]'(by decide)
def caseUsing := variableChecks[4]'(by decide)
def missing := variableChecks[5]'(by decide)
def destructuring := variableChecks[6]'(by decide)
def resourcePattern := variableChecks[7]'(by decide)
def definiteInitializer := variableChecks[8]'(by decide)
def definiteType := variableChecks[9]'(by decide)
def definiteContext := variableChecks[10]'(by decide)
def named := variableChecks[11]'(by decide)

def entries : RankedChecks :=
  [(empty, 312), (trailing, 313), (resourceIn, 314), (ambientUsing, 315), (caseUsing, 316),
   (missing, 317), (destructuring, 318), (resourcePattern, 319), (definiteInitializer, 320),
   (definiteType, 321), (definiteContext, 322), (named, 323)]

theorem empty_index : syntaxChecks[312]? = some empty := by
  rw [← List.head?_drop]
  rfl

theorem trailing_index : syntaxChecks[313]? = some trailing := by
  rw [← List.head?_drop]
  rfl

theorem resource_in_index : syntaxChecks[314]? = some resourceIn := by
  rw [← List.head?_drop]
  rfl

theorem ambient_using_index : syntaxChecks[315]? = some ambientUsing := by
  rw [← List.head?_drop]
  rfl

theorem case_using_index : syntaxChecks[316]? = some caseUsing := by
  rw [← List.head?_drop]
  rfl

theorem missing_index : syntaxChecks[317]? = some missing := by
  rw [← List.head?_drop]
  rfl

theorem destructuring_index : syntaxChecks[318]? = some destructuring := by
  rw [← List.head?_drop]
  rfl

theorem resource_pattern_index : syntaxChecks[319]? = some resourcePattern := by
  rw [← List.head?_drop]
  rfl

theorem definite_initializer_index : syntaxChecks[320]? = some definiteInitializer := by
  rw [← List.head?_drop]
  rfl

theorem definite_type_index : syntaxChecks[321]? = some definiteType := by
  rw [← List.head?_drop]
  rfl

theorem definite_context_index : syntaxChecks[322]? = some definiteContext := by
  rw [← List.head?_drop]
  rfl

theorem named_index : syntaxChecks[323]? = some named := by
  rw [← List.head?_drop]
  rfl

def segment : CheckSegment where
  entries := entries
  closed := by
    simp only [entries, List.map_cons, List.map_nil, List.filterMap_cons, indexedCheck,
      empty_index, trailing_index, resource_in_index, ambient_using_index, case_using_index,
      missing_index, destructuring_index, resource_pattern_index, definite_initializer_index,
      definite_type_index, definite_context_index, named_index, Option.map_some,
      List.filterMap_nil]
  stable := by
    intro p mem
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      intro env v issue <;> rfl

end Spec.TypeScript.Full.VariableCheck
