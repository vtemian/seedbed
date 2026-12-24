import Spec.TypeScript.Full.CheckChoiceObjectCheck
import Spec.TypeScript.Full.CheckSegments

namespace Spec.TypeScript.Full.Objects

def cover := objectChecks[0]'(by decide)
def optional := objectChecks[5]'(by decide)
def definite := objectChecks[6]'(by decide)
def privateName := objectChecks[7]'(by decide)
def bigintName := objectChecks[8]'(by decide)
def computed := objectChecks[9]'(by decide)

def leading : RankedChecks := [(cover, 56)]

def trailing : RankedChecks :=
  [(optional, 61), (definite, 62), (privateName, 63), (bigintName, 64), (computed, 65)]

theorem cover_index : syntaxChecks[56]? = some cover := by
  rw [← List.head?_drop]
  rfl

theorem optional_index : syntaxChecks[61]? = some optional := by
  rw [← List.head?_drop]
  rfl

theorem definite_index : syntaxChecks[62]? = some definite := by
  rw [← List.head?_drop]
  rfl

theorem private_index : syntaxChecks[63]? = some privateName := by
  rw [← List.head?_drop]
  rfl

theorem bigint_index : syntaxChecks[64]? = some bigintName := by
  rw [← List.head?_drop]
  rfl

theorem computed_index : syntaxChecks[65]? = some computed := by
  rw [← List.head?_drop]
  rfl

def first : CheckSegment where
  entries := leading
  closed := by
    simp only [leading, List.map_cons, List.map_nil, List.filterMap_cons, indexedCheck,
      cover_index, Option.map_some, List.filterMap_nil]
  stable := by
    intro p mem
    rw [leading, List.mem_singleton] at mem
    subst p
    intro env v issue
    rfl

def last : CheckSegment where
  entries := trailing
  closed := by
    simp only [trailing, List.map_cons, List.map_nil, List.filterMap_cons, indexedCheck,
      optional_index, definite_index, private_index, bigint_index, computed_index,
      Option.map_some, List.filterMap_nil]
  stable := by
    intro p mem
    simp only [trailing, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;>
      intro env v issue <;> rfl

def segment : CheckSegment :=
  first.append ((CheckSegment.ofGroup ChoiceObjectCheck.group ChoiceObjectCheck.registered
    ChoiceObjectCheck.independent).append last)

theorem entries_eq : segment.entries =
    leading ++ (ChoiceObjectCheck.group.entries ++ trailing) := rfl

end Spec.TypeScript.Full.Objects
