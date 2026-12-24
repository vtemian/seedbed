import Spec.TypeScript.Full.CheckDialectRank

namespace Spec.TypeScript.Full.AbruptCheck

def duplicate := abruptChecks[0]'(by decide)
def lineBreak := abruptChecks[1]'(by decide)
def outside := abruptChecks[2]'(by decide)
def inStatic := abruptChecks[3]'(by decide)
def setter := abruptChecks[4]'(by decide)

def entries : RankedChecks :=
  [(duplicate, 14), (lineBreak, 15), (outside, 16), (inStatic, 17), (setter, 18)]

theorem duplicate_index : syntaxChecks[14]? = some duplicate := by
  rw [← List.head?_drop]
  rfl

theorem lineBreak_index : syntaxChecks[15]? = some lineBreak := by
  rw [← List.head?_drop]
  rfl

theorem outside_index : syntaxChecks[16]? = some outside := by
  rw [← List.head?_drop]
  rfl

theorem static_index : syntaxChecks[17]? = some inStatic := by
  rw [← List.head?_drop]
  rfl

theorem setter_index : syntaxChecks[18]? = some setter := by
  rw [← List.head?_drop]
  rfl

theorem positions : (entries.map Prod.snd).filterMap indexedCheck = entries := by
  simp only [entries, List.map_cons, List.map_nil, List.filterMap_cons, indexedCheck,
    duplicate_index, lineBreak_index, outside_index, static_index, setter_index,
    Option.map_some, List.filterMap_nil]

theorem independent : IgnoresRegex entries := by
  intro p mem
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;> intro env v issue <;> rfl

end Spec.TypeScript.Full.AbruptCheck
