import Spec.TypeScript.Full.CheckDialectRank
import Spec.TypeScript.Full.CheckOperator

namespace Spec.TypeScript.Full.OperatorCheck

def coalescing := operatorChecks[0]'(by decide)
def optionalTag := operatorChecks[1]'(by decide)
def deleteOperand := operatorChecks[2]'(by decide)
def deletePrivate := operatorChecks[3]'(by decide)

def entries : RankedChecks :=
  [(coalescing, 32), (optionalTag, 33), (deleteOperand, 34), (deletePrivate, 35)]

theorem coalescing_index : syntaxChecks[32]? = some coalescing := by
  rw [← List.head?_drop]
  rfl

theorem tag_index : syntaxChecks[33]? = some optionalTag := by
  rw [← List.head?_drop]
  rfl

theorem operand_index : syntaxChecks[34]? = some deleteOperand := by
  rw [← List.head?_drop]
  rfl

theorem private_index : syntaxChecks[35]? = some deletePrivate := by
  rw [← List.head?_drop]
  rfl

def active : CheckMask
  | .operator_check, _ => true
  | rule, label => DialectCheck.active rule label

theorem ranked : rankedChecks active = entries ++ rankedChecks DialectCheck.active := by
  rw [ranked_at active (positions := [32, 33, 34, 35, 328, 329, 330, 331, 332, 333])
    (by decide +kernel), DialectCheck.ranked]
  simp only [List.filterMap_cons, indexedCheck, coalescing_index, tag_index, operand_index,
    private_index, EnumCheck.index, DialectCheck.duplicate_index, DialectCheck.empty_index,
    DialectCheck.comma_index, DialectCheck.assertion_index, DialectCheck.arrow_index,
    Option.map_some, List.filterMap_nil, entries, List.cons_append, List.nil_append]

theorem independent : IgnoresRegex (rankedChecks active) := by
  rw [ranked]
  intro p mem
  rcases List.mem_append.mp mem with registered | tail
  · simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at registered
    rcases registered with rfl | rfl | rfl | rfl <;> intro env v issue <;> rfl
  · exact DialectCheck.independent p tail

end Spec.TypeScript.Full.OperatorCheck
