import Spec.TypeScript.Traversal

namespace Spec.TypeScript

def hasEscape (src : Source) (pos width : Nat) : Bool :=
  ((src.drop pos).take width).contains 92

namespace Initial

def Shape.syntaxKeyword {α} : Shape α → Option TokenKind
  | .variableDeclarationList .kwConst _ => some .kwConst
  | .ifStatement .. => some .kwIf
  | .numberKeyword => some .kwNumber
  | _ => none

def Shape.keywordWidth {α} (kind : Shape α) : Nat :=
  ((kind.syntaxKeyword.bind TokenKind.word).map (fun w => w.codes.length)).getD 0

def keywordEscape (src : Source) (node : Node) : Option Nat :=
  if hasEscape src node.span.start node.kind.keywordWidth then some node.span.start else none

def firstKeywordEscape (src : Source) (root : Node) : Option Nat :=
  root.preorder.findSome? (keywordEscape src)

theorem firstKeywordEscape_none {src : Source} (root : Node) :
    firstKeywordEscape src root = none ↔
      ∀ n ∈ root.preorder, hasEscape src n.span.start n.kind.keywordWidth = false := by
  simp [firstKeywordEscape, List.findSome?_eq_none_iff, keywordEscape]

theorem firstKeywordEscape_plain {src : Source} (root : Node) (h : 92 ∉ src) :
    firstKeywordEscape src root = none := by
  apply (firstKeywordEscape_none root).mpr
  intro n _
  apply Bool.eq_false_iff.mpr
  intro he
  exact h (List.mem_of_mem_drop (List.mem_of_mem_take (List.contains_iff_mem.mp he)))

theorem firstKeywordEscape_some {src : Source} {root : Node} {pos : Nat} :
    firstKeywordEscape src root = some pos ↔
      ∃ before n after, root.preorder = before ++ n :: after ∧
        hasEscape src n.span.start n.kind.keywordWidth = true ∧ n.span.start = pos ∧
        ∀ x ∈ before, hasEscape src x.span.start x.kind.keywordWidth = false := by
  simp [firstKeywordEscape, List.findSome?_eq_some_iff, keywordEscape, and_assoc]

end Initial

end Spec.TypeScript
