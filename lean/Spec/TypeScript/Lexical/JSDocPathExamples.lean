import Spec.TypeScript.Lexical.JSDocPath

namespace Spec.TypeScript

open Spec.Lexical (utf8_text)

private def path (text : String) := jsdocPathRun (utf8_text text) 0 .outside

example : (path "pkg-a#Foo`T`🍐,U").toOption = some 16 := by decide +kernel
example : (path "pkg/**/x)}").toOption = some 9 := by decide +kernel
example : (path "x\r\n\u0085\u00A0\u2028\u2029\uFFFD,").toOption = some 16 := by decide +kernel
example : [" ", "\t", "\x0b", "\x0c", ",", "}", ""].all
    (fun s => (path ("pkg" ++ s)).toOption == some 3) = true := by decide +kernel

example : (path "\\u{61},").toOption = some 6 := by decide +kernel
example : (path "\\u{30},").toOption = some 5 := by decide +kernel
example : (path "x\\u{30},").toOption = some 7 := by decide +kernel
example : (path "x-\\u{30},").toOption = some 8 := by decide +kernel
example : (path "\\u0061-\\u{30},").toOption = some 12 := by decide +kernel
example : (path "\\u0061b-\\u{30},").toOption = some 13 := by decide +kernel
example : (path "\\u{110000,").toOption = some 9 := by decide +kernel
example : path "\\u{61," = .error ⟨.unterminatedUnicodeEscape, 5⟩ := by cbv
example : path "\\u{61" = .error ⟨.unexpectedEndOfText, 5⟩ := by cbv
example : jsdocPathRun [65, 128] 0 .outside = .error ⟨.invalidUtf8, 1⟩ := by cbv
example : jsdocPathRun [] 1 .outside = .error ⟨.invalidPosition, 1⟩ := by cbv

end Spec.TypeScript
