import Spec.TypeScript.Full.CheckTupleRun
import Spec.TypeScript.Full.CheckDialectRank

namespace Spec.TypeScript.Full.TupleCheck

private def following : List SyntaxCheck :=
  typeContextChecks ++ predicateChecks ++ indexChecks ++ typeOperatorChecks ++ placementChecks ++
    ambientChecks ++ ambientModuleChecks ++ namespaceChecks ++ importClauseChecks ++
    importArgumentChecks ++ attributeChecks ++ regexChecks ++ variableChecks ++
    localChecks ++ dialectChecks ++ dynamicNameChecks ++ formChecks

private theorem suffix : syntaxChecks.drop 187 = tupleChecks ++ following := by
  have tail : tupleChecks ++ following <:+ syntaxChecks := by
    unfold syntaxChecks following
    simp only [← List.append_assoc, List.suffix_append_self_iff]
    exact List.suffix_append _ _
  rw [List.suffix_iff_eq_drop, checkAlternatives_size,
    show (tupleChecks ++ following).length = 165 from by decide +kernel] at tail
  exact tail.symm

theorem required_index : syntaxChecks[187]? = some required := by
  rw [← List.head?_drop, suffix]
  rfl

theorem repeated_index : syntaxChecks[188]? = some repeated := by
  rw [← List.head?_drop, show 188 = 187 + 1 from rfl, ← List.drop_drop, suffix]
  rfl

theorem after_index : syntaxChecks[189]? = some afterRest := by
  rw [← List.head?_drop, show 189 = 187 + 2 from rfl, ← List.drop_drop, suffix]
  rfl

theorem optional_index : syntaxChecks[190]? = some optional := by
  rw [← List.head?_drop, show 190 = 187 + 3 from rfl, ← List.drop_drop, suffix]
  rfl

theorem trailing_index : syntaxChecks[191]? = some trailing := by
  rw [← List.head?_drop, show 191 = 187 + 4 from rfl, ← List.drop_drop, suffix]
  rfl

theorem misplaced_index : syntaxChecks[192]? = some misplaced := by
  rw [← List.head?_drop, show 192 = 187 + 5 from rfl, ← List.drop_drop, suffix]
  rfl

def active : CheckMask
  | .tuple_check, _ => true
  | r, name => DialectCheck.active r name

def group : RankedChecks :=
  [(required, 187), (repeated, 188), (afterRest, 189), (optional, 190),
   (trailing, 191), (misplaced, 192)]

theorem ranked : rankedChecks active = group ++ rankedChecks DialectCheck.active := by
  rw [ranked_at active (positions := [187, 188, 189, 190, 191, 192, 328, 329, 330, 331, 332, 333])
    (by decide +kernel), DialectCheck.ranked]
  simp only [List.filterMap_cons, indexedCheck, required_index, repeated_index, after_index,
    optional_index, trailing_index, misplaced_index, EnumCheck.index, DialectCheck.duplicate_index,
    DialectCheck.empty_index, DialectCheck.comma_index, DialectCheck.assertion_index,
    DialectCheck.arrow_index, Option.map_some, List.filterMap_nil, group, List.cons_append,
    List.nil_append]

theorem independent : IgnoresRegex (rankedChecks active) := by
  rw [ranked]
  intro p mem
  rcases List.mem_append.mp mem with left | right
  · simp only [group, List.mem_cons, List.not_mem_nil, or_false] at left
    rcases left with rfl | rfl | rfl | rfl | rfl | rfl <;> intro env v issue <;> rfl
  · exact DialectCheck.independent p right

end Spec.TypeScript.Full.TupleCheck
