import Spec.TypeScript.Full.CheckSegments

namespace Spec.TypeScript.Full.JSDocCheck

def docs := localChecks[0]'(by decide)
def pre := localChecks[1]'(by decide)
def post := localChecks[2]'(by decide)
def dot := localChecks[3]'(by decide)

def entries : RankedChecks := [(docs, 324), (pre, 325), (post, 326), (dot, 327)]

theorem suffix : syntaxChecks.drop 324 =
    localChecks ++ dialectChecks ++ dynamicNameChecks ++ formChecks := by
  have tail : localChecks ++ dialectChecks ++ dynamicNameChecks ++ formChecks <:+
      syntaxChecks := by
    unfold syntaxChecks
    apply List.suffix_append_self_iff.mpr
    apply List.suffix_append_self_iff.mpr
    apply List.suffix_append_self_iff.mpr
    exact List.suffix_append _ _
  rw [List.suffix_iff_eq_drop, checkAlternatives_size] at tail
  exact tail.symm

theorem docs_index : syntaxChecks[324]? = some docs := by
  rw [← List.head?_drop, suffix]
  rfl

theorem pre_index : syntaxChecks[325]? = some pre := by
  rw [← List.head?_drop, show 325 = 324 + 1 from rfl, ← List.drop_drop, suffix]
  rfl

theorem post_index : syntaxChecks[326]? = some post := by
  rw [← List.head?_drop, show 326 = 324 + 2 from rfl, ← List.drop_drop, suffix]
  rfl

theorem dot_index : syntaxChecks[327]? = some dot := by
  rw [← List.head?_drop, show 327 = 324 + 3 from rfl, ← List.drop_drop, suffix]
  rfl

def segment : CheckSegment where
  entries := entries
  closed := by
    simp only [entries, List.map_cons, List.map_nil, List.filterMap_cons, indexedCheck,
      docs_index, pre_index, post_index, dot_index, Option.map_some, List.filterMap_nil]
  stable := by
    intro p mem
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> intro env v issue <;> rfl

def docIssue (s : Span) : SyntaxIssue :=
  ⟨.jsdoc_type_check, ⟨"documentation_only", by decide⟩, s, 324⟩

def markIssue (postfix_ : Bool) (s : Span) : SyntaxIssue :=
  if postfix_ then ⟨.jsdoc_type_check, ⟨"postfix", by decide⟩, s, 326⟩
  else ⟨.jsdoc_type_check, ⟨"prefix", by decide⟩, s, 325⟩

def dotIssue (s : Span) : SyntaxIssue :=
  ⟨.jsdoc_type_check, ⟨"dotted_arguments", by decide⟩, s, 327⟩

private theorem index {i : Nat} {c : SyntaxCheck} (found : syntaxChecks[i]? = some c) :
    checkAlternatives[i]? = some (c.rule, c.alternative.val) := by
  rw [checkAlternatives, List.getElem?_map, found]
  rfl

theorem doc_key : checkAlternatives[324]? = some (.jsdoc_type_check, "documentation_only") :=
  index docs_index

theorem pre_key : checkAlternatives[325]? = some (.jsdoc_type_check, "prefix") :=
  index pre_index

theorem post_key : checkAlternatives[326]? = some (.jsdoc_type_check, "postfix") :=
  index post_index

theorem dot_key : checkAlternatives[327]? = some (.jsdoc_type_check, "dotted_arguments") :=
  index dot_index

end Spec.TypeScript.Full.JSDocCheck
