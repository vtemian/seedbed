import Spec.TypeScript.JavaScript.Grammar

namespace Spec.TypeScript.JavaScript.Angle

open Full (Node Kind)

def expression (lang : Language) (mode : Mode) (text : String) : Initial.Reply Node :=
  Initial.run (grammar lang) (Initial.ascii text) 96 .expression (.root mode) 0

structure View where
  stop : Nat
  nodes : List (Kind × Span)
  tokens : List (TokenKind × Goal × Span)
  comparisons : List (String × Nat × Nat)
  deriving DecidableEq

def view : Initial.Reply Node → Option View
  | .hit n stop tr =>
    some ⟨stop, n.preorder.map fun x => (x.kind, x.span),
      tr.tokens.map fun t => (t.kind, t.goal, t.span),
      tr.marks.filterMap fun m =>
        if m.rule == .relational && m.label != "operand" then some (m.label, m.start, m.stop)
        else none⟩
  | _ => none

def tokens (opening : Goal) : List (TokenKind × Goal × Span) :=
  [(.identifier, .normal, ⟨0, 1⟩), (.less, opening, ⟨1, 2⟩), (.identifier, .normal, ⟨2, 3⟩),
   (.greater, .normal, ⟨3, 4⟩), (.leftParen, .normal, ⟨4, 5⟩),
   (.identifier, .normal, ⟨5, 6⟩), (.rightParen, .normal, ⟨6, 7⟩)]

def comparisons : View :=
  ⟨7, [(.binaryExpression, ⟨0, 7⟩), (.binaryExpression, ⟨0, 3⟩),
    (.identifier, ⟨0, 1⟩), (.lessThanToken, ⟨1, 2⟩), (.identifier, ⟨2, 3⟩),
    (.greaterThanToken, ⟨3, 4⟩), (.parenthesizedExpression, ⟨4, 7⟩), (.identifier, ⟨5, 6⟩)],
    tokens .normal, [("less", 1, 3), ("greater", 3, 7)]⟩

def call : View :=
  ⟨7, [(.callExpression, ⟨0, 7⟩), (.identifier, ⟨0, 1⟩), (.typeReference, ⟨2, 3⟩),
    (.identifier, ⟨2, 3⟩), (.identifier, ⟨5, 6⟩)], tokens .typeDelimiter, []⟩

theorem javascript_comparisons (goal : SourceType) (mode : Mode) :
    view (expression (.javascript goal) mode "f<T>(x)") = some comparisons := by
  change view (expression (.javascript .script) mode "f<T>(x)") = some comparisons
  cases mode <;> decide +kernel

theorem typescript_call (mode : Mode) :
    view (expression .typescript mode "f<T>(x)") = some call := by
  cases mode <;> decide +kernel

private def root (lang : Language) (mode : Mode) (text : String) : Option Kind :=
  match expression lang mode text with
  | .hit n stop _ => if stop = text.length then some n.kind else none
  | .fail _ => none

private def failure (mode : Mode) (text : String) : Option Initial.Failure :=
  match expression (.javascript .script) mode text with
  | .hit .. => none
  | .fail why => some why

example : failure .ts "<T>x" = some .miss := by decide +kernel
example : root .typescript .ts "<T>x" = some .typeAssertionExpression := by decide +kernel
example : failure .ts "<T>(x)=>x" = some .miss := by decide +kernel
example : root .typescript .ts "<T>(x)=>x" = some .arrowFunction := by decide +kernel
example : failure .tsx "<T,>(x)=>x" = some (.syntaxError 2) := by decide +kernel
example : root .typescript .tsx "<T,>(x)=>x" = some .arrowFunction := by decide +kernel
example : failure .tsx "async <T,>(x)=>x" = some (.syntaxError 9) := by decide +kernel
example : root .typescript .tsx "async <T,>(x)=>x" = some .arrowFunction := by decide +kernel
example : failure .tsx "<A<T> />" = some (.syntaxError 2) := by decide +kernel
example : root .typescript .tsx "<A<T> />" = some .jsxSelfClosingElement := by decide +kernel
example : root (.javascript .module) .tsx "<A />" = some .jsxSelfClosingElement := by decide +kernel
example : failure .ts "<A />" = some .miss := by decide +kernel
example : failure .ts "f?.<T>(x)" = some (.syntaxError 3) := by decide +kernel
example : root (.javascript .script) .ts "f?.(x)" = some .callExpression := by decide +kernel
example : root (.javascript .module) .tsx "async(x)=>x" = some .arrowFunction := by decide +kernel
example : root (.javascript .module) .tsx "(x)=>x" = some .arrowFunction := by decide +kernel

theorem async_comparison (mode : Mode) :
    (match expression (.javascript .script) mode "[async < x, y]" with
    | .hit n 14 tr => n.preorder.map Node.kind ==
        [.arrayLiteralExpression, .binaryExpression, .identifier, .lessThanToken, .identifier, .identifier] &&
      tr.tokens.map Token.kind ==
        [.leftBracket, .kwAsync, .less, .identifier, .comma, .identifier, .rightBracket]
    | _ => false) = true := by cases mode <;> decide +kernel

theorem jsx_attributes :
    (match expression (.javascript .module) .tsx "<A extends B/>" with
    | .hit n 14 _ => n.preorder.map Node.kind ==
        [.jsxSelfClosingElement, .identifier, .jsxAttributes, .jsxAttribute, .identifier,
          .jsxAttribute, .identifier]
    | _ => false) = true := by decide +kernel

example : (match expression .typescript .tsx "[async < x, y]" with
    | .fail (.syntaxError 13) => true
    | _ => false) = true := by decide +kernel
example : (match expression .typescript .tsx "<A extends B/>" with
    | .fail (.syntaxError 12) => true
    | _ => false) = true := by decide +kernel

example : (match expression (.javascript .script) .tsx "a<<b>>c" with
    | .hit n 7 tr => n.preorder.map Node.kind ==
        [.binaryExpression, .binaryExpression, .identifier, .lessThanLessThanToken,
         .identifier, .greaterThanGreaterThanToken, .identifier] &&
      tr.tokens.map Token.kind == [.identifier, .leftShift, .identifier, .rightShift, .identifier]
    | _ => false) = true := by decide +kernel

end Spec.TypeScript.JavaScript.Angle
