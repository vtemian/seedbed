import Spec.TypeScript.Form

namespace Spec.TypeScript.Initial

structure Items (α : Type) where
  span : Span
  values : List α
  trailingComma : Bool := false
  deriving Repr

inductive Shape (α : Type) where
  | identifier
  | numberKeyword
  | thisKeyword
  | typeReference (name : α) (arguments : Option (Items α))
  | typeParameter (name : α)
  | parameter (name : α) (annotation : Option α)
  | numericLiteral
  | bigIntLiteral
  | stringLiteral
  | regularExpressionLiteral
  | parenthesizedExpression (value : α)
  | slashToken
  | greaterThanGreaterThanToken
  | equalsGreaterThanToken
  | binaryExpression (lhs op rhs : α)
  | propertyAccessExpression (base name : α)
  | callExpression (base : α) (types : Option (Items α)) (args : Items α)
  | arrowFunction (types params : Items α) (arrow body : α)
  | jsxSelfClosingElement (tagName : α) (types : Option (Items α)) (attrs : α)
  | jsxAttributes (properties : Items α)
  | jsxAttribute (name value : α)
  | jsxExpression (value : α)
  | sourceFile (statements : Items α) (endOfFile : α)
  | endOfFileToken
  | variableStatement (declarationList : α)
  | variableDeclarationList (keyword : TokenKind) (declarations : Items α)
  | variableDeclaration (name : α) (annotation : Option α) (initializer : α)
  | expressionStatement (value : α)
  | ifStatement (condition yes : α) (otherwise : Option α)
  deriving Repr

inductive Node where
  | mk (span : Span) (kind : Shape Node)
  deriving Repr

def Node.span : Node → Span
  | .mk s _ => s

def Node.kind : Node → Shape Node
  | .mk _ k => k

structure Delimited where
  span : Span
  items : Items Node
  deriving Repr

abbrev Value : Rule → Type
  | .file => Items Node
  | .type_arguments | .type_parameters | .parameter_list => Delimited
  | .white_space | .line_terminator | .line_terminator_sequence => Nat
  | .conflict_marker => Nat
  | .source_character | .utf8_sequence | .duplicate_jsx_attribute => Empty
  | .source_start | .single_line_comment | .multi_line_comment | .trivia => Empty
  | .unicode_escape | .identifier_start | .identifier_part => Empty
  | .identifier_name | .private_identifier | .jsx_identifier | .keyword | .contextual_word => Empty
  | .digits | .decimal_integer | .fraction | .exponent | .binary_integer | .octal_integer
  | .hex_integer | .legacy_integer | .bigint | .numeric_literal => Empty
  | .line_continuation | .legacy_escape | .hex_escape | .escape_sequence
  | .string_character | .string_literal => Empty
  | .punctuator | .optional_chain_punctuator | .division_punctuator
  | .type_open | .type_close | .type_prefix => Empty
  | .regexp_escape | .regexp_class | .regexp_body | .regexp_flags | .regexp_literal => Empty
  | .template_escape | .no_substitution_template | .template_head
  | .template_middle | .template_tail => Empty
  | .jsx_text | .jsx_attribute_string | .jsx_delimiter => Empty
  | .type | .annotation | .type_parameter | .type_assertion
  | .statement | .variable_statement | .expression | .assignment_expression
  | .arrow_function | .conditional_expression | .shift | .multiplicative
  | .left_hand_side | .primary_expression | .jsx_self_closing_element
  | .jsx_attribute | .concise_body => Node

abbrev Body (r : Rule) := Form Value r

scoped infixr:65 " ⋄ " => Form.seq

def tok {r} (kind : TokenKind) : Body r Token := .tok .normal kind

def opt {r α} (a : Body r α) : Body r (Option α) :=
  .choice (.map some a) (.map (fun _ => none) .here)

def identAs {r} (role : NameRole) : Body r Node :=
  .map (fun t => ⟨t.span, .identifier⟩) (.name .normal role)

def ident {r} : Body r Node := identAs .ordinary

end Spec.TypeScript.Initial
