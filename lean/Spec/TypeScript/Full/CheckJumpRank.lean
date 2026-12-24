import Spec.TypeScript.Full.CheckAbruptRank

namespace Spec.TypeScript.Full.JumpCheck

def unboundBreak := jumpChecks[0]'(by decide)
def unboundContinue := jumpChecks[1]'(by decide)
def crossing := jumpChecks[2]'(by decide)
def duplicate := jumpChecks[3]'(by decide)
def breakTarget := jumpChecks[4]'(by decide)
def continueTarget := jumpChecks[5]'(by decide)

def entries : RankedChecks :=
  [(unboundBreak, 8), (unboundContinue, 9), (crossing, 10),
    (duplicate, 11), (breakTarget, 12), (continueTarget, 13)]

theorem unboundBreak_index : syntaxChecks[8]? = some unboundBreak := by
  rw [← List.head?_drop]
  rfl

theorem unboundContinue_index : syntaxChecks[9]? = some unboundContinue := by
  rw [← List.head?_drop]
  rfl

theorem crossing_index : syntaxChecks[10]? = some crossing := by
  rw [← List.head?_drop]
  rfl

theorem duplicate_index : syntaxChecks[11]? = some duplicate := by
  rw [← List.head?_drop]
  rfl

theorem breakTarget_index : syntaxChecks[12]? = some breakTarget := by
  rw [← List.head?_drop]
  rfl

theorem continueTarget_index : syntaxChecks[13]? = some continueTarget := by
  rw [← List.head?_drop]
  rfl

theorem positions : (entries.map Prod.snd).filterMap indexedCheck = entries := by
  simp only [entries, List.map_cons, List.map_nil, List.filterMap_cons, indexedCheck,
    unboundBreak_index, unboundContinue_index, crossing_index, duplicate_index, breakTarget_index,
    continueTarget_index, Option.map_some, List.filterMap_nil]

theorem independent : IgnoresRegex entries := by
  intro p mem
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> intro env v issue <;> rfl

end Spec.TypeScript.Full.JumpCheck
