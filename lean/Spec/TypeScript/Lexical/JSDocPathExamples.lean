import Spec.TypeScript.Lexical.JSDocPath

namespace Spec.TypeScript

open Spec.Lexical (utf8_text)

private def path (text : String) := jsdocPathRun (utf8_text text) 0 .outside

example : path "pkg-a#Foo`T`🍐,U" = .ok 16 := by decide +kernel
example : path "pkg/**/x)}" = .ok 9 := by decide +kernel
example : path "x\r\n\u0085\u00A0\u2028\u2029\uFFFD," = .ok 16 := by decide +kernel
example : [" ", "\t", "\x0b", "\x0c", ",", "}", ""].all
    (fun s => (path ("pkg" ++ s)).toOption == some 3) = true := by decide +kernel

example : path "\\u{61}," = .ok 6 := by decide +kernel
example : path "\\u{30}," = .ok 5 := by decide +kernel
example : path "x\\u{30}," = .ok 7 := by decide +kernel
example : path "x-\\u{30}," = .ok 8 := by decide +kernel
example : path "\\u0061-\\u{30}," = .ok 12 := by decide +kernel
example : path "\\u0061b-\\u{30}," = .ok 13 := by decide +kernel
example : path "\\u{110000," = .ok 9 := by decide +kernel
example : path "\\u{61," = .error ⟨.unterminatedUnicodeEscape, 5⟩ := by decide +kernel
example : path "\\u{61" = .error ⟨.unexpectedEndOfText, 5⟩ := by decide +kernel
example : jsdocPathRun [65, 128] 0 .outside = .error ⟨.invalidUtf8, 1⟩ := by decide +kernel
example : jsdocPathRun [] 1 .outside = .error ⟨.invalidPosition, 1⟩ := by decide +kernel

end Spec.TypeScript
