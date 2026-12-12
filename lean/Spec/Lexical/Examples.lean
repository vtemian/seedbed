import Spec.Lexical.Names
import Spec.Lexical.Numbers
import Spec.Lexical.Operators

namespace Spec.Lexical.Examples

open Spec.Lexical

theorem thirty_five_keywords : keywords.length = 35 := by decide

theorem soft_keywords_are_names : soft_keywords.all (fun word => name_kind (ascii word) == .Name) := by
  decide

theorem forty_eight_operators_and_delimiters : OP.length = 48 := by decide

example : identifiers (ascii "if x") 0 = .ok ⟨.KwIf, 0, 2⟩ := by decide +kernel

example : identifiers (ascii "True") 0 = .ok ⟨.KwTrue, 0, 4⟩ := by decide +kernel

example : identifiers (ascii "true") 0 = .ok ⟨.Name, 0, 4⟩ := by decide +kernel

example : identifiers (ascii "x if") 2 = .ok ⟨.KwIf, 2, 4⟩ := by decide +kernel

example : identifiers (ascii "match x") 0 = .ok ⟨.Name, 0, 5⟩ := by decide +kernel

example : identifiers (ascii "_1 = 2") 0 = .ok ⟨.Name, 0, 2⟩ := by decide +kernel

example : identifiers (ascii "a+b") 0 = .ok ⟨.Name, 0, 1⟩ := by decide +kernel

example : identifiers (utf8_text "ifé") 0 = .ok ⟨.Name, 0, 4⟩ := by decide +kernel

example : identifiers (utf8_text "aé€") 0 = .ok ⟨.Name, 0, 3⟩ := by decide +kernel

example : identifiers (utf8_text "a·b") 0 = .ok ⟨.Name, 0, 4⟩ := by decide +kernel

example : identifiers (utf8_text "℘") 0 = .ok ⟨.Name, 0, 3⟩ := by decide +kernel

example : identifiers (utf8_text "ﬁ") 0 = .ok ⟨.Name, 0, 3⟩ := by decide +kernel

example : identifiers (utf8_text "𝑥 = 1") 0 = .ok ⟨.Name, 0, 4⟩ := by decide +kernel

example : identifiers (utf8_text "蛇") 0 = .ok ⟨.Name, 0, 3⟩ := by decide +kernel

example : identifiers (utf8_text "€") 0 = .error (.UnexpectedByte 0) := by decide +kernel

example : identifiers (utf8_text "·a") 0 = .error (.UnexpectedByte 0) := by decide +kernel

example : identifiers (utf8_text " ") 0 = .error (.UnexpectedByte 0) := by decide +kernel

example : identifiers (utf8_text "́a") 0 = .error (.UnexpectedByte 0) := by decide +kernel

example : identifiers [0xC3] 0 = .error (.UnexpectedByte 0) := by decide +kernel

example : identifiers [0xC1, 0xBF] 0 = .error (.UnexpectedByte 0) := by decide +kernel

example : identifiers [0xED, 0xA0, 0x80] 0 = .error (.UnexpectedByte 0) := by decide +kernel

example : identifiers [0xF4, 0x90, 0x80, 0x80] 0 = .error (.UnexpectedByte 0) := by decide +kernel

example : identifiers [0x61, 0xC3, 0x61] 0 = .ok ⟨.Name, 0, 1⟩ := by decide +kernel

example : numbers (ascii "7") 0 = .ok ⟨.Number, 0, 1⟩ := by decide +kernel

example : numbers (ascii "100_000") 0 = .ok ⟨.Number, 0, 7⟩ := by decide +kernel

example : numbers (ascii "0x_1f") 0 = .ok ⟨.Number, 0, 5⟩ := by decide +kernel

example : numbers (ascii "0b_1110_0101") 0 = .ok ⟨.Number, 0, 12⟩ := by decide +kernel

example : numbers (ascii "0o177") 0 = .ok ⟨.Number, 0, 5⟩ := by decide +kernel

example : numbers (ascii "00") 0 = .ok ⟨.Number, 0, 2⟩ := by decide +kernel

example : numbers (ascii "0_0") 0 = .ok ⟨.Number, 0, 3⟩ := by decide +kernel

example : numbers (ascii "077.010") 0 = .ok ⟨.Number, 0, 7⟩ := by decide +kernel

example : numbers (ascii "012j") 0 = .ok ⟨.Number, 0, 4⟩ := by decide +kernel

example : numbers (ascii "1_000.000_1e1_0j") 0 = .ok ⟨.Number, 0, 16⟩ := by decide +kernel

example : numbers (ascii "10.") 0 = .ok ⟨.Number, 0, 3⟩ := by decide +kernel

example : numbers (ascii ".001") 0 = .ok ⟨.Number, 0, 4⟩ := by decide +kernel

example : numbers (ascii "1.166e-5") 0 = .ok ⟨.Number, 0, 8⟩ := by decide +kernel

example : numbers (ascii "1..2") 0 = .ok ⟨.Number, 0, 2⟩ := by decide +kernel

example : numbers (ascii "3.14J") 0 = .ok ⟨.Number, 0, 5⟩ := by decide +kernel

example : numbers (ascii "1if x else 2") 0 = .ok ⟨.Number, 0, 1⟩ := by decide +kernel

example : numbers (ascii "1ifx") 0 = .ok ⟨.Number, 0, 1⟩ := by decide +kernel

example : numbers (ascii "[1for y in z]") 1 = .ok ⟨.Number, 1, 2⟩ := by decide +kernel

example : numbers (ascii "1else") 0 = .ok ⟨.Number, 0, 1⟩ := by decide +kernel

example : numbers (ascii "09else") 0 = .ok ⟨.Number, 0, 2⟩ := by decide +kernel

example : numbers (ascii "0xfor") 0 = .ok ⟨.Number, 0, 3⟩ := by decide +kernel

example : numbers (utf8_text "1é") 0 = .ok ⟨.Number, 0, 1⟩ := by decide +kernel

example : numbers (ascii "012") 0 = .error (.UnexpectedByte 0) := by decide +kernel

example : numbers (ascii "012_") 0 = .error (.UnexpectedByte 3) := by decide +kernel

example : numbers (ascii "1abc") 0 = .error (.UnexpectedByte 1) := by decide +kernel

example : numbers (ascii "1andx") 0 = .error (.UnexpectedByte 1) := by decide +kernel

example : numbers (utf8_text "1andé") 0 = .error (.UnexpectedByte 1) := by decide +kernel

example : numbers (ascii "1_") 0 = .error (.UnexpectedByte 1) := by decide +kernel

example : numbers (ascii "1__2") 0 = .error (.UnexpectedByte 1) := by decide +kernel

example : numbers (ascii "1.__class__") 0 = .error (.UnexpectedByte 2) := by decide +kernel

example : numbers (ascii "0x") 0 = .error (.UnexpectedByte 2) := by decide +kernel

example : numbers (ascii "0x__1f") 0 = .error (.UnexpectedByte 3) := by decide +kernel

example : numbers (ascii "0b2") 0 = .error (.UnexpectedByte 2) := by decide +kernel

example : numbers (ascii "0b12") 0 = .error (.UnexpectedByte 3) := by decide +kernel

example : numbers (ascii "0o1_8") 0 = .error (.UnexpectedByte 3) := by decide +kernel

example : numbers (ascii "1e") 0 = .error (.UnexpectedByte 1) := by decide +kernel

example : numbers (ascii "1e+") 0 = .error (.UnexpectedByte 3) := by decide +kernel

example : numbers (ascii "1.5e-x") 0 = .error (.UnexpectedByte 5) := by decide +kernel

example : numbers (ascii "1jx") 0 = .error (.UnexpectedByte 2) := by decide +kernel

example : operators (ascii "**=") 0 = .ok ⟨.DoubleStarEqual, 0, 3⟩ := by decide +kernel

example : operators (ascii "**") 0 = .ok ⟨.DoubleStar, 0, 2⟩ := by decide +kernel

example : operators (ascii "*x") 0 = .ok ⟨.Star, 0, 1⟩ := by decide +kernel

example : operators (ascii "//=") 0 = .ok ⟨.DoubleSlashEqual, 0, 3⟩ := by decide +kernel

example : operators (ascii "<<=") 0 = .ok ⟨.LeftShiftEqual, 0, 3⟩ := by decide +kernel

example : operators (ascii "->") 0 = .ok ⟨.Rarrow, 0, 2⟩ := by decide +kernel

example : operators (ascii ":=") 0 = .ok ⟨.ColonEqual, 0, 2⟩ := by decide +kernel

example : operators (ascii "!=") 0 = .ok ⟨.NotEqual, 0, 2⟩ := by decide +kernel

example : operators (ascii "=>") 0 = .ok ⟨.Equal, 0, 1⟩ := by decide +kernel

example : operators (ascii "...") 0 = .ok ⟨.Ellipsis, 0, 3⟩ := by decide +kernel

example : operators (ascii "....") 0 = .ok ⟨.Ellipsis, 0, 3⟩ := by decide +kernel

example : operators (ascii "....") 3 = .ok ⟨.Dot, 3, 4⟩ := by decide +kernel

example : operators (ascii "..") 0 = .ok ⟨.Dot, 0, 1⟩ := by decide +kernel

example : operators (ascii "<>") 0 = .ok ⟨.Less, 0, 1⟩ := by decide +kernel

example : operators (ascii "<>") 1 = .ok ⟨.Greater, 1, 2⟩ := by decide +kernel

example : operators (ascii "!") 0 = .error (.UnexpectedByte 0) := by decide +kernel

example : operators (ascii "a $") 2 = .error (.UnexpectedByte 2) := by decide +kernel

example : operators (ascii "?") 0 = .error (.UnexpectedByte 0) := by decide +kernel

example : operators (ascii "`") 0 = .error (.UnexpectedByte 0) := by decide +kernel

end Spec.Lexical.Examples
