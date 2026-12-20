import Spec.TypeScript.Lexical.NumericLiteral
import Spec.TypeScript.Lexical.StringFlags
import Spec.TypeScript.Lexical.StringLiteralValid
import Spec.TypeScript.Tree

namespace Spec.TypeScript.Initial

def replayNumber (src : Source) (span : Span) : Option NumericLiteral :=
  match numericLiteral src span.start with
  | .ok (some n) => if n.stop = span.stop ∧ n.bigint = false then some n else none
  | _ => none

theorem replayNumber_iff {src : Source} {span : Span} {n : NumericLiteral} :
    replayNumber src span = some n ↔
      numericLiteral src span.start = .ok (some n) ∧ n.stop = span.stop ∧ n.bigint = false := by
  unfold replayNumber
  cases numericLiteral src span.start with
  | error => simp
  | ok r =>
    cases r with
    | none => simp
    | some m => split <;> simp_all <;> grind

def replayStringLiteral (src : Source) (span : Span) : Option StringLiteral :=
  match stringLiteral src span.start with
  | .ok (some s) => if s.span = span then some s else none
  | _ => none

theorem replayStringLiteral_iff {src : Source} {span : Span} {s : StringLiteral} :
    replayStringLiteral src span = some s ↔
      stringLiteral src span.start = .ok (some s) ∧ s.span = span := by
  unfold replayStringLiteral
  cases stringLiteral src span.start with
  | error => simp
  | ok r =>
    cases r with
    | none => simp
    | some t => split <;> simp_all <;> grind

theorem replayStringLiteral_of_scan {src : Source} {pos : Nat} {s : StringLiteral}
    (h : stringLiteral src pos = .ok (some s)) :
    replayStringLiteral src s.span = some s := by
  rw [replayStringLiteral_iff, (stringLiteral_valid h).1]
  exact ⟨h, rfl⟩

inductive Field (α : Type) where
  | child (node : Option α)
  | children (items : Option (Items α))
  | spelling
  | identifierValue
  | keyword (token : TokenKind)
  | numericFlags
  | stringValue
  | hasExtendedUnicodeEscape
  | absent

def Shape.project {α} : Shape α → String × List (String × Field α)
  | .identifier => ("Identifier", [("spelling", .spelling), ("value", .identifierValue)])
  | .numberKeyword => ("NumberKeyword", [])
  | .thisKeyword => ("ThisKeyword", [])
  | .typeReference name args =>
    ("TypeReference", [("typeName", .child (some name)), ("typeArguments", .children args)])
  | .typeParameter name =>
    ("TypeParameter", [("modifiers", .children none), ("name", .child (some name)),
      ("constraint", .child none), ("default", .child none), ("expression", .child none)])
  | .parameter name annot =>
    ("Parameter", [("modifiers", .children none), ("dotDotDotToken", .child none),
      ("name", .child (some name)), ("questionToken", .child none), ("type", .child annot),
      ("initializer", .child none)])
  | .numericLiteral =>
    ("NumericLiteral", [("spelling", .spelling), ("numericLiteralFlags", .numericFlags)])
  | .bigIntLiteral => ("BigIntLiteral", [("spelling", .spelling)])
  | .stringLiteral =>
    ("StringLiteral", [("spelling", .spelling), ("value", .stringValue),
      ("singleQuote", .absent), ("hasExtendedUnicodeEscape", .hasExtendedUnicodeEscape)])
  | .regularExpressionLiteral => ("RegularExpressionLiteral", [("spelling", .spelling)])
  | .parenthesizedExpression e => ("ParenthesizedExpression", [("expression", .child (some e))])
  | .slashToken => ("SlashToken", [])
  | .greaterThanGreaterThanToken => ("GreaterThanGreaterThanToken", [])
  | .equalsGreaterThanToken => ("EqualsGreaterThanToken", [])
  | .binaryExpression lhs op rhs =>
    ("BinaryExpression", [("left", .child (some lhs)), ("operatorToken", .child (some op)),
      ("right", .child (some rhs))])
  | .propertyAccessExpression base name =>
    ("PropertyAccessExpression", [("expression", .child (some base)), ("questionDotToken", .child none),
      ("name", .child (some name))])
  | .callExpression base types args =>
    ("CallExpression", [("expression", .child (some base)), ("questionDotToken", .child none),
      ("typeArguments", .children types), ("arguments", .children (some args))])
  | .arrowFunction types params arrow body =>
    ("ArrowFunction", [("modifiers", .children none), ("typeParameters", .children (some types)),
      ("parameters", .children (some params)), ("type", .child none),
      ("equalsGreaterThanToken", .child (some arrow)), ("body", .child (some body)),
      ("typeArguments", .children none)])
  | .jsxSelfClosingElement name types attrs =>
    ("JsxSelfClosingElement", [("tagName", .child (some name)), ("typeArguments", .children types),
      ("attributes", .child (some attrs))])
  | .jsxAttributes properties => ("JsxAttributes", [("properties", .children (some properties))])
  | .jsxAttribute name value =>
    ("JsxAttribute", [("name", .child (some name)), ("initializer", .child (some value))])
  | .jsxExpression e =>
    ("JsxExpression", [("dotDotDotToken", .child none), ("expression", .child (some e))])
  | .sourceFile statements eof =>
    ("SourceFile", [("statements", .children (some statements)), ("endOfFileToken", .child (some eof))])
  | .endOfFileToken => ("EndOfFileToken", [])
  | .variableStatement decls => ("VariableStatement", [("modifiers", .children none),
      ("declarationList", .child (some decls))])
  | .variableDeclarationList kw decls =>
    ("VariableDeclarationList", [("keyword", .keyword kw), ("declarations", .children (some decls))])
  | .variableDeclaration name annot value =>
    ("VariableDeclaration", [("name", .child (some name)), ("exclamationToken", .child none),
      ("type", .child annot), ("initializer", .child (some value))])
  | .expressionStatement value => ("ExpressionStatement", [("expression", .child (some value))])
  | .ifStatement condition yes otherwise =>
    ("IfStatement", [("expression", .child (some condition)), ("thenStatement", .child (some yes)),
      ("elseStatement", .child otherwise)])

end Spec.TypeScript.Initial
