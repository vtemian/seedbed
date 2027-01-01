import Spec.TypeScript.JavaScript.File

namespace Spec.TypeScript.JavaScript.FileExamples

inductive Outcome where
  | error (why : Initial.Failure)
  | ok (stop : Nat) (eof : Span) (tokens : Nat) (kinds : List Full.Kind)
  deriving DecidableEq

def shape : Initial.Reply File → Outcome
  | .fail why => .error why
  | .hit (items, eof) _ tr =>
    .ok items.span.stop eof.span tr.tokens.length
      ((items.values.flatMap Full.Node.preorder).map Full.Node.kind)

private def read (s : String) (kind : FileKind) (goal : SourceType) : Outcome :=
  shape (parse (Spec.Lexical.utf8_text s) kind goal 128)

example : read "" .js .script = .ok 0 ⟨0, 0⟩ 1 [] := by decide +kernel
example : read "/*π*/\r\n" .jsx .module = .ok 0 ⟨8, 8⟩ 1 [] := by decide +kernel
example : read "π;//π" .js .module =
    .ok 3 ⟨7, 7⟩ 3 [.expressionStatement, .identifier] := by decide +kernel
example : read "x;  }" .js .script = .error (.syntaxError 4) := by decide +kernel
example : read "  /*a*/ }" .mjs .script = .error (.syntaxError 8) := by decide +kernel
example : shape (parse [125, 255] .js .script 0) =
    .error (.lexical ⟨.invalidUtf8, 1⟩) := by decide +kernel
example : shape (parse [] .js .script 0) = .error .exhausted := by decide +kernel

def divide : Outcome :=
  .ok 10 ⟨10, 10⟩ 6 [.expressionStatement, .binaryExpression, .binaryExpression,
    .identifier, .slashToken, .identifier, .slashToken, .identifier]

def regex : Outcome :=
  .ok 10 ⟨10, 10⟩ 3 [.expressionStatement, .awaitExpression, .regularExpressionLiteral]

theorem script_divides : read "await /x/g" .cjs .module = divide := by decide +kernel
theorem module_awaits : read "await /x/g" .mjs .script = regex := by decide +kernel
example : read "await /x/g" .jsx .script = divide := by decide +kernel
example : read "await /x/g" .jsx .module = regex := by decide +kernel
example : read "await" .js .module = .error (.syntaxError 5) := by decide +kernel
example : read "await" .js .script =
    .ok 5 ⟨5, 5⟩ 2 [.expressionStatement, .identifier] := by decide +kernel
example : read "await\nx" .js .script = .ok 7 ⟨7, 7⟩ 3
    [.expressionStatement, .identifier, .expressionStatement, .identifier] := by decide +kernel
example : read "await\nx" .js .module = .ok 7 ⟨7, 7⟩ 3
    [.expressionStatement, .awaitExpression, .identifier] := by decide +kernel
example : read "function f(){await(x)}" .mjs .script = .ok 22 ⟨22, 22⟩ 11
    [.functionDeclaration, .identifier, .block, .expressionStatement, .callExpression,
     .identifier, .identifier] := by decide +kernel
example : read "async function f(){await(x)}" .cjs .module = .ok 28 ⟨28, 28⟩ 12
    [.functionDeclaration, .asyncKeyword, .identifier, .block, .expressionStatement,
     .awaitExpression, .parenthesizedExpression, .identifier] := by decide +kernel

example : read "await /x/g; export {}" .js .script = .ok 21 ⟨21, 21⟩ 10
    [.expressionStatement, .binaryExpression, .binaryExpression, .identifier, .slashToken,
     .identifier, .slashToken, .identifier, .exportDeclaration, .namedExports] := by decide +kernel
example : read "import('m')" .cjs .script = .ok 11 ⟨11, 11⟩ 5
    [.expressionStatement, .callExpression, .importKeyword, .stringLiteral] := by decide +kernel
example : read "import.meta" .mjs .script = .ok 11 ⟨11, 11⟩ 4
    [.expressionStatement, .metaProperty, .identifier] := by decide +kernel
example : read "<A/>" .js .module = .error (.syntaxError 0) := by decide +kernel
example : read "<A/>" .jsx .module = .ok 4 ⟨4, 4⟩ 5
    [.expressionStatement, .jsxSelfClosingElement, .identifier, .jsxAttributes] := by decide +kernel

end Spec.TypeScript.JavaScript.FileExamples
