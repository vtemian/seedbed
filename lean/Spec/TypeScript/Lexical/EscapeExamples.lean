import Spec.TypeScript.Lexical.Escape

namespace Spec.TypeScript

private def ascii (text : String) : Source := text.toList.map Char.toNat

example : unicodeEscape (ascii "\\u0000") 0 = some ⟨0, 6, .fixed⟩ := by decide +kernel
example : unicodeEscape (ascii "x\\u00610") 1 = some ⟨97, 7, .fixed⟩ := by decide +kernel
example : unicodeEscape (ascii "\\uFfFf") 0 = some ⟨0xFFFF, 6, .fixed⟩ := by decide +kernel
example : unicodeEscape (ascii "\\uD800") 0 = some ⟨0xD800, 6, .fixed⟩ := by decide +kernel
example : unicodeEscape (ascii "\\u{dfff}") 0 = some ⟨0xDFFF, 8, .braced⟩ := by decide +kernel
example : unicodeEscape (ascii "\\u{0}") 0 = some ⟨0, 5, .braced⟩ := by decide +kernel
example : unicodeEscape (ascii "#\\u{10000}x") 1 = some ⟨0x10000, 10, .braced⟩ :=
  by decide +kernel
example : unicodeEscape (ascii "\\u{10FffF}") 0 = some ⟨0x10FFFF, 10, .braced⟩ :=
  by decide +kernel
example : unicodeEscape (ascii "\\u{" ++ List.replicate 20 48 ++ ascii "10400}") 0 =
    some ⟨0x10400, 29, .braced⟩ := by decide +kernel

example : ["", "\\", "\\u", "\\U0061", "u0061", "\\x61", "\\u012", "\\u00g0", "\\u01_0",
    "\\u{", "\\u{}", "\\u{_}", "\\u{-1}", "\\u{110000}", "\\u{FFFFFFFFFFFFFFFF}"].all
    (fun text => (unicodeEscape (ascii text) 0).isNone) = true := by decide +kernel

example : unicodeEscape (ascii "\\u0061") 6 = none ∧ unicodeEscape [] 1 = none :=
  by decide +kernel

example : escapeHead (ascii "\\u{61") 0 = some (.braced, ⟨97, 5⟩) ∧
    unicodeEscape (ascii "\\u{61") 0 = none := by decide +kernel
example : escapeHead (ascii "x\\u{30g}") 1 = some (.braced, ⟨48, 6⟩) ∧
    unicodeEscape (ascii "x\\u{30g}") 1 = none := by decide +kernel
example : escapeHead (ascii "\\u{61_0}") 0 = some (.braced, ⟨97, 5⟩) ∧
    unicodeEscape (ascii "\\u{61_0}") 0 = none := by decide +kernel

end Spec.TypeScript
