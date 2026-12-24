import Spec.TypeScript.Full.CheckJumpRank
import Spec.TypeScript.Full.CheckTarget

namespace Spec.TypeScript.Full.LoopCheck

def multiple := loopChecks[0]'(by decide)
def initialized := loopChecks[1]'(by decide)
def annotated := loopChecks[2]'(by decide)
def asyncName := loopChecks[3]'(by decide)
def context := loopChecks[4]'(by decide)
def inStatic := loopChecks[5]'(by decide)
def destructured := loopChecks[6]'(by decide)
def invalid := targetChecks[4]'(by decide)
def optional := targetChecks[5]'(by decide)

def heads : RankedChecks :=
  [(multiple, 19), (initialized, 20), (annotated, 21), (asyncName, 22),
    (context, 23), (inStatic, 24), (destructured, 25)]

def targets : RankedChecks := [(invalid, 30), (optional, 31)]

theorem multiple_index : syntaxChecks[19]? = some multiple := by
  rw [← List.head?_drop]
  rfl

theorem initialized_index : syntaxChecks[20]? = some initialized := by
  rw [← List.head?_drop]
  rfl

theorem annotated_index : syntaxChecks[21]? = some annotated := by
  rw [← List.head?_drop]
  rfl

theorem async_index : syntaxChecks[22]? = some asyncName := by
  rw [← List.head?_drop]
  rfl

theorem context_index : syntaxChecks[23]? = some context := by
  rw [← List.head?_drop]
  rfl

theorem static_index : syntaxChecks[24]? = some inStatic := by
  rw [← List.head?_drop]
  rfl

theorem destructured_index : syntaxChecks[25]? = some destructured := by
  rw [← List.head?_drop]
  rfl

theorem invalid_index : syntaxChecks[30]? = some invalid := by
  rw [← List.head?_drop]
  rfl

theorem optional_index : syntaxChecks[31]? = some optional := by
  rw [← List.head?_drop]
  rfl

theorem head_positions : (heads.map Prod.snd).filterMap indexedCheck = heads := by
  simp only [heads, List.map_cons, List.map_nil, List.filterMap_cons, indexedCheck,
    multiple_index, initialized_index, annotated_index, async_index, context_index, static_index,
    destructured_index, Option.map_some, List.filterMap_nil]

theorem target_positions : (targets.map Prod.snd).filterMap indexedCheck = targets := by
  simp only [targets, List.map_cons, List.map_nil, List.filterMap_cons, indexedCheck,
    invalid_index, optional_index, Option.map_some, List.filterMap_nil]

theorem head_independent : IgnoresRegex heads := by
  intro p mem
  simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro env v issue <;> rfl

theorem target_independent : IgnoresRegex targets := by
  intro p mem
  simp only [targets, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> intro env v issue <;> rfl

end Spec.TypeScript.Full.LoopCheck
