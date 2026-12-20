import Spec.TypeScript.Lexical.IdentifierUnit

namespace Spec.TypeScript

open Spec.Lexical (utf8_text)

private def unitCase (text : String) (expected : IdentifierUnit) (canStart : Bool) : Bool :=
  let src := utf8_text text
  let start := if canStart then some expected else none
  (identifierStart src 0).toOption == some start &&
    (identifierPart src 0).toOption == some (some expected)

example : unitCase "$" ⟨36, 1, none⟩ true ∧
    unitCase "\\u0024" ⟨36, 6, some .fixed⟩ true ∧
    unitCase "𐐀" ⟨0x10400, 4, none⟩ true ∧
    unitCase "\\u{10400}" ⟨0x10400, 9, some .braced⟩ true := by decide +kernel

example : unitCase "0" ⟨48, 1, none⟩ false ∧
    unitCase "\\u{30}" ⟨48, 6, some .braced⟩ false ∧
    unitCase "\u0301" ⟨0x301, 2, none⟩ false ∧
    unitCase "\\u0301" ⟨0x301, 6, some .fixed⟩ false := by decide +kernel

example : unitCase "\u200C" ⟨0x200C, 3, none⟩ false ∧
    unitCase "\\u200C" ⟨0x200C, 6, some .fixed⟩ false ∧
    unitCase "\u200D" ⟨0x200D, 3, none⟩ false ∧
    unitCase "\\u{200D}" ⟨0x200D, 8, some .braced⟩ false := by decide +kernel

example : ["\\uD800", "\\u{DFFF}", "\\uD801\\uDC00", "\\u00", "\\u{}"].all (fun text =>
    let src := utf8_text text
    (identifierStart src 0).toOption == some none &&
      (identifierPart src 0).toOption == some none) = true := by decide +kernel

example : identifierStart (utf8_text "\\u{30") 0 = .ok none := by with_unfolding_all rfl
example : identifierPart (utf8_text "\\u{30") 0 = .error ⟨.unexpectedEndOfText, 5⟩ :=
  by with_unfolding_all rfl
example : identifierStart (utf8_text "x\\u{61G}") 1 = .error ⟨.unterminatedUnicodeEscape, 6⟩ :=
  by with_unfolding_all rfl
example : identifierPart (utf8_text "x\\u0039y") 1 = .ok (some ⟨57, 7, some .fixed⟩) :=
  by with_unfolding_all rfl

example : identifierStart [0x80] 0 = .error ⟨.invalidUtf8, 0⟩ := by with_unfolding_all rfl
example : identifierPart [120, 0xE2, 0x80] 1 = .error ⟨.invalidUtf8, 1⟩ := by with_unfolding_all rfl
example : identifierStart [120] 1 = .ok none := by with_unfolding_all rfl
example : identifierPart [120] 2 = .error ⟨.invalidPosition, 2⟩ := by with_unfolding_all rfl

end Spec.TypeScript
