import Spec.TypeScript.Lexical.TemplateEscape

namespace Spec.TypeScript

private def bytes := Lexical.utf8_text

private def recovers (text : String) (start stop : Nat) (d : Diagnostic) : Bool :=
  let src := bytes text
  match templateEscape src start false, templateEscape src start true with
  | .error e, .ok (some u) => decide (e = d ∧ u = .invalid ⟨start, stop⟩ d)
  | _, _ => false

example : recovers "🍐\\8" 4 6 ⟨.nonOctalDecimalEscape, 4⟩ := by decide +kernel
example : recovers "\\08" 0 2 ⟨.legacyOctalEscape, 0⟩ := by decide +kernel
example : recovers "\\3777" 0 4 ⟨.legacyOctalEscape, 0⟩ := by decide +kernel
example : recovers "\\777" 0 3 ⟨.legacyOctalEscape, 0⟩ := by decide +kernel
example : recovers "\\x1`" 0 3 ⟨.hexDigitExpected, 3⟩ := by decide +kernel
example : recovers "\\uabc${0}" 0 5 ⟨.hexDigitExpected, 5⟩ := by decide +kernel
example : recovers "\\x\\u0042" 0 2 ⟨.hexDigitExpected, 2⟩ := by decide +kernel
example : recovers "\\u{}" 0 4 ⟨.hexDigitExpected, 3⟩ := by decide +kernel
example : recovers "\\u{12" 0 5 ⟨.unexpectedEndOfText, 5⟩ := by decide +kernel
example : recovers "\\u{1${x}" 0 4 ⟨.unterminatedUnicodeEscape, 4⟩ := by decide +kernel
example : recovers "\\u{110000abcdef}`" 0 16 ⟨.unicodeOutOfRange, 3⟩ := by decide +kernel

example : (templateEscape (bytes "\\x\\u0042") 2 true).toOption =
    some (some (.decoded ⟨some 66, 8, .fixed⟩)) := by decide +kernel
example : (templateEscape (bytes "\\uD800") 0 false).toOption =
    some (some (.decoded ⟨some 0xD800, 6, .fixed⟩)) := by decide +kernel
example : (templateEscape (bytes "\\u{DFFF}") 0 true).toOption =
    some (some (.decoded ⟨some 0xDFFF, 8, .braced⟩)) := by decide +kernel
example : (templateEscape (bytes "\\🍐") 0 true).toOption =
    some (some (.decoded ⟨some 0x1F350, 5, .identity⟩)) := by decide +kernel

private def failsBoth (src : Source) (d : Diagnostic) : Bool :=
  match templateEscape src 0 false, templateEscape src 0 true with
  | .error e, .error f => decide (e = d ∧ f = d)
  | _, _ => false

example : failsBoth [92] ⟨.unexpectedEndOfText, 1⟩ := by decide +kernel
example : failsBoth [92, 0xC2] ⟨.invalidUtf8, 1⟩ := by decide +kernel

end Spec.TypeScript
