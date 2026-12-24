import Proofs.TypeScript.Parser.Decode
import Spec.TypeScript.Traversal
open Aeneas Aeneas.Std

namespace seedbed_typescript.tree.children

open Spec.TypeScript Spec.TypeScript.Initial seedbed_typescript.parser

def groups : NodeKind → List (List NodeId)
  | .Identifier | .ThisKeyword | .NumberKeyword | .NumericLiteral | .BigIntLiteral
  | .StringLiteral | .RegularExpressionLiteral
  | .SlashToken | .GreaterThanGreaterThanToken | .EqualsGreaterThanToken | .EndOfFileToken => []
  | .TypeParameter x | .ParenthesizedExpression x | .JsxExpression x
  | .VariableStatement x | .ExpressionStatement x => [ [x] ]
  | .TypeReference nameId args => [ [nameId], args.toList.flatMap fun xs => xs.values.val ]
  | .Parameter nameId annotation => [ [nameId], annotation.toList ]
  | .BinaryExpression lhs op rhs => [ [lhs], [op], [rhs] ]
  | .PropertyAccessExpression x y | .JsxAttribute x y => [ [x], [y] ]
  | .CallExpression base types args =>
    [ [base], types.toList.flatMap fun xs => xs.values.val, args.values.val ]
  | .ArrowFunction types params arrow body => [types.values.val, params.values.val, [arrow], [body] ]
  | .JsxSelfClosingElement tag types attrs =>
    [ [tag], types.toList.flatMap fun xs => xs.values.val, [attrs] ]
  | .JsxAttributes xs | .VariableDeclarationList _ xs => [xs.values.val]
  | .SourceFile statements eof => [statements.values.val, [eof] ]
  | .VariableDeclaration nameId annotation value => [ [nameId], annotation.toList, [value] ]
  | .IfStatement condition yes otherwise => [ [condition], [yes], otherwise.toList ]

theorem field_bound (k : NodeKind) : (groups k).length ≤ 4 := by
  cases k <;> simp [groups]

theorem index_bound {k : NodeKind} {ids : List NodeId} (h : ids ∈ groups k) :
    ids.length ≤ Usize.max := by
  have one : 1 ≤ Usize.max := by scalar_tac
  cases k
  all_goals repeat first | cases ‹Option tree.Items› | cases ‹Option NodeId›
  all_goals simp [groups] at h
  all_goals grind

private theorem decoded_values {src : Source} {t : Table} {xs : tree.Items} {v : Initial.Items Initial.Node}
    (h : decodeItems src t xs = some v) : xs.values.val.mapM (resolve t) = some v.values := by
  unfold decodeItems at h
  split at h
  · obtain ⟨_, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hv
  · contradiction

theorem decoded_groups {src : Source} {t : Table} {k : tree.NodeKind} {shape : Shape Initial.Node}
    (h : decodeKind src t k = some shape) :
    (groups k).flatten.mapM (resolve t) = some shape.children := by
  cases k
  all_goals repeat first | cases ‹Option tree.Items› | cases ‹Option tree.NodeId›
  all_goals
    simp [decodeKind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    repeat
      obtain ⟨_, hx, h⟩ := h
      try replace hx := decoded_values hx
    simp [groups, Shape.children, Shape.project, Field.nodes, List.mapM_append, *]

end seedbed_typescript.tree.children
