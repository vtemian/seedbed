import Proofs.TypeScript.Parser.Arena
import Spec.TypeScript.Tree
open Aeneas Aeneas.Std

namespace seedbed_typescript.parser

open Spec.TypeScript

abbrev Table := List (Option Initial.Node)

def resolve (t : Table) (i : tree.NodeId) : Option Initial.Node :=
  t[i.val]?.join

def decodeItems (src : Source) (t : Table) (xs : tree.Items) : Option (Initial.Items Initial.Node) :=
  if xs.span.start.val ≤ xs.span.stop.val ∧ xs.span.stop.val ≤ src.length then
    (xs.values.val.mapM (resolve t)).map (fun vs => ⟨specSpan xs.span, vs, xs.trailing_comma⟩)
  else none

def decodeKind (src : Source) (t : Table) (k : tree.NodeKind) : Option (Initial.Shape Initial.Node) :=
  let one := resolve t
  let many := decodeItems src t
  match k with
  | .Identifier => some .identifier
  | .ThisKeyword => some .thisKeyword
  | .NumberKeyword => some .numberKeyword
  | .TypeReference nameId args => do
    return .typeReference (← one nameId) (← args.mapM many)
  | .TypeParameter nameId => do return .typeParameter (← one nameId)
  | .Parameter nameId annotation => do
    return .parameter (← one nameId) (← annotation.mapM one)
  | .NumericLiteral => some .numericLiteral
  | .BigIntLiteral => some .bigIntLiteral
  | .StringLiteral => some .stringLiteral
  | .RegularExpressionLiteral => some .regularExpressionLiteral
  | .ParenthesizedExpression value => do return .parenthesizedExpression (← one value)
  | .SlashToken => some .slashToken
  | .GreaterThanGreaterThanToken => some .greaterThanGreaterThanToken
  | .EqualsGreaterThanToken => some .equalsGreaterThanToken
  | .BinaryExpression lhs op rhs => do
    return .binaryExpression (← one lhs) (← one op) (← one rhs)
  | .PropertyAccessExpression base nameId => do
    return .propertyAccessExpression (← one base) (← one nameId)
  | .CallExpression base types args => do
    return .callExpression (← one base) (← types.mapM many) (← many args)
  | .ArrowFunction types params arrow body => do
    return .arrowFunction (← many types) (← many params) (← one arrow) (← one body)
  | .JsxSelfClosingElement tagName types attrs => do
    return .jsxSelfClosingElement (← one tagName) (← types.mapM many) (← one attrs)
  | .JsxAttributes properties => do return .jsxAttributes (← many properties)
  | .JsxAttribute nameId value => do return .jsxAttribute (← one nameId) (← one value)
  | .JsxExpression value => do return .jsxExpression (← one value)
  | .SourceFile statements eof => do return .sourceFile (← many statements) (← one eof)
  | .EndOfFileToken => some .endOfFileToken
  | .VariableStatement decls => do return .variableStatement (← one decls)
  | .VariableDeclarationList keyword decls => do
    return .variableDeclarationList (specTokenKind keyword) (← many decls)
  | .VariableDeclaration nameId annotation value => do
    return .variableDeclaration (← one nameId) (← annotation.mapM one) (← one value)
  | .ExpressionStatement value => do return .expressionStatement (← one value)
  | .IfStatement condition yes otherwise => do
    return .ifStatement (← one condition) (← one yes) (← otherwise.mapM one)

def decodeNode (src : Source) (t : Table) (n : tree.Node) : Option Initial.Node :=
  if n.span.start.val ≤ n.span.stop.val ∧ n.span.stop.val ≤ src.length then
    (decodeKind src t n.kind).map (Initial.Node.mk (specSpan n.span))
  else none

theorem decodeNode_span {src : Source} {t : Table} {n : tree.Node} {v : Initial.Node}
    (h : decodeNode src t n = some v) :
    v.span = specSpan n.span ∧ v.span.start ≤ v.span.stop ∧ v.span.stop ≤ src.length := by
  unfold decodeNode at h
  split at h
  next hs =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl, hs⟩
  · contradiction

end seedbed_typescript.parser
