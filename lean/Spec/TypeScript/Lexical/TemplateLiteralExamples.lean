import Spec.TypeScript.Lexical.TemplateLiteral

namespace Spec.TypeScript

private def bytes := Lexical.utf8_text

private def hit (src : Source) (pos : Nat) (continuation tagged : Bool)
    (delimiter : TemplateDelimiter) (stop : Nat) (value : List Nat)
    (issue : Option Diagnostic := none) : Bool :=
  match templateLiteral src pos continuation tagged with
  | .ok (some t) =>
    decide (t.span = ⟨pos, stop⟩ ∧ t.continuation = continuation ∧ t.delimiter = delimiter ∧
      TemplateLiteral.value src t = value ∧ t.characters.findSome? TemplateUnit.issue = issue)
  | _ => false

private def failure (src : Source) (pos : Nat) (continuation tagged : Bool) : Option Diagnostic :=
  match templateLiteral src pos continuation tagged with
  | .error d => some d
  | _ => none

private def fragments := bytes "🍐`a${0}${1}b`;"

example : hit fragments 4 false false .substitution 8 [97] := by decide +kernel
example : hit fragments 9 true false .substitution 12 [] := by decide +kernel
example : hit fragments 13 true false .backtick 16 [98] := by decide +kernel
example : hit (bytes "``;") 0 false false .backtick 2 [] := by decide +kernel
example : hit (bytes "`$}`") 0 false false .backtick 4 [36, 125] := by decide +kernel
example : hit (bytes "`\\`\\${x}`") 0 false false .backtick 9 [96, 36, 123, 120, 125] := by decide +kernel
example : hit (bytes "}\\\\${x}") 0 true false .substitution 5 [92] := by decide +kernel
example : hit (bytes "`🍐\\uD800`") 0 false true .backtick 12
    [0xD83C, 0xDF50, 0xD800] := by decide +kernel
example : hit (bytes "`\r\r\n\n\u2028\u2029`") 0 false false .backtick 12
    [10, 10, 10, 0x2028, 0x2029] := by decide +kernel
example : hit (bytes "}a\\\r\n\\\u2028b`") 0 true true .backtick 11 [97, 98] := by decide +kernel

private def escaped := bytes "`\\x41\\8\\u0042`"

example : hit escaped 0 false true .backtick 14 [65, 92, 56, 66]
    (some ⟨.nonOctalDecimalEscape, 5⟩) := by decide +kernel
example : failure escaped 0 false false = some ⟨.nonOctalDecimalEscape, 5⟩ := by decide +kernel
example : hit (bytes "}\\x1${0}") 0 true true .substitution 6 [92, 120, 49]
    (some ⟨.hexDigitExpected, 4⟩) := by decide +kernel
example : failure (bytes "}\\x1${0}") 0 true false = some ⟨.hexDigitExpected, 4⟩ := by decide +kernel
example : failure (bytes "`\\7\\9${") 0 false false = some ⟨.legacyOctalEscape, 1⟩ := by decide +kernel
example : failure (bytes "`\\x") 0 false false = some ⟨.unterminatedTemplate, 3⟩ := by decide +kernel
example : failure (bytes "}\\x") 0 true false = some ⟨.hexDigitExpected, 3⟩ := by decide +kernel
example : failure (bytes "}\\x") 0 true true = some ⟨.unterminatedTemplate, 3⟩ := by decide +kernel
example : failure (bytes "`\\u{12") 0 false false =
    some ⟨.unterminatedTemplate, 6⟩ := by decide +kernel
example : failure (bytes "}\\u{12") 0 true false =
    some ⟨.unexpectedEndOfText, 6⟩ := by decide +kernel
example : failure (bytes "`\\8\\") 0 false false = some ⟨.unexpectedEndOfText, 4⟩ := by decide +kernel
example : failure [96, 0xFF] 0 false true = some ⟨.invalidUtf8, 1⟩ := by decide +kernel

example : (templateLiteral fragments 4 true true).toOption = some none := by decide +kernel
example : (templateLiteral fragments 9 false false).toOption = some none := by decide +kernel
example : (templateLiteral fragments 1 false false).toOption = some none := by decide +kernel
example : (templateLiteral [] 1 true false).toOption = some none := by decide +kernel

end Spec.TypeScript
