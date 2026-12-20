import Spec.TypeScript.Lexical.IdentifierName

namespace Spec.TypeScript

open Spec.Lexical (utf8_text)

private def nameCase (read : Source → Nat → NameResult)
    (text : String) (span : Span) (decoded : String) (fixed braced : Bool) : Bool :=
  match read (utf8_text text) span.start with
  | .ok (some name) =>
    name.span == span && name.value == decoded.toList.map Char.toNat &&
      name.fixed == fixed && name.braced == braced
  | _ => false

example : nameCase identifierName "\\u0061b\\u{63};" ⟨0, 13⟩ "abc" true true := by decide +kernel
example : nameCase identifierName "\\u0069z\\u{66};" ⟨0, 13⟩ "izf" true true := by decide +kernel
example : nameCase identifierName "$_0\\u0020x" ⟨0, 3⟩ "$_0" false false := by decide +kernel

example : nameCase identifierName "x𐐀\u0301\u200C\u200D;" ⟨1, 13⟩
    "𐐀\u0301\u200C\u200D" false false := by decide +kernel
example : (identifierName (utf8_text "\u0301a") 0).toOption = some none := by decide +kernel

example : nameCase privateIdentifier "#x;" ⟨0, 2⟩ "#x" false false := by decide +kernel
example : nameCase privateIdentifier "x#\\u0069f;" ⟨1, 9⟩ "#if" true false := by decide +kernel
example : nameCase privateIdentifier "#\\u{10400}0;" ⟨0, 11⟩ "#𐐀0" false true :=
  by decide +kernel
example : privateIdentifier (utf8_text "#1") 0 = .error ⟨.unexpectedByte, 0⟩ :=
  by with_unfolding_all rfl
example : privateIdentifier (utf8_text "x#\\u0030") 1 = .error ⟨.unexpectedByte, 1⟩ :=
  by with_unfolding_all rfl

example : nameCase identifierName "x-9:y" ⟨0, 1⟩ "x" false false := by decide +kernel
example : nameCase jsxIdentifierName "x-9:y" ⟨0, 3⟩ "x-9" false false := by decide +kernel
example : nameCase jsxIdentifierName "x\\u002Dy" ⟨0, 1⟩ "x" false false := by decide +kernel
example : jsxIdentifierName (utf8_text "-x") 0 = .ok none := by with_unfolding_all rfl

example : (match identifierName (utf8_text "x𐐀\\u{30G}") 1 with
    | .error ⟨.unterminatedUnicodeEscape, 10⟩ => true
    | _ => false) = true := by decide +kernel
example : privateIdentifier (utf8_text "#\\u{61") 0 = .error ⟨.unexpectedEndOfText, 6⟩ :=
  by with_unfolding_all rfl
example : identifierName [97, 0xC2] 0 = .error ⟨.invalidUtf8, 1⟩ := by with_unfolding_all rfl
example : identifierName [] 1 = .error ⟨.invalidPosition, 1⟩ := by with_unfolding_all rfl

end Spec.TypeScript
