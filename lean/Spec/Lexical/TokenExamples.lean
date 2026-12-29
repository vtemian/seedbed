import Spec.Lexical.Tokens

namespace Spec.Lexical.Examples

open Spec.Lexical

example : tokens (utf8_text "if x:\n  y\nz\n") =
    .ok [⟨.KwIf, 0, 2⟩, ⟨.Name, 3, 4⟩, ⟨.Colon, 4, 5⟩, ⟨.Newline, 5, 6⟩, ⟨.Indent, 6, 8⟩,
      ⟨.Name, 8, 9⟩, ⟨.Newline, 9, 10⟩, ⟨.Dedent, 10, 10⟩, ⟨.Name, 10, 11⟩,
      ⟨.Newline, 11, 12⟩, ⟨.EndOfFile, 12, 12⟩] := by
  decide +kernel

example : tokens (utf8_text "if x:\n\tif y:\n\t\tz\nw\n") =
    .ok [⟨.KwIf, 0, 2⟩, ⟨.Name, 3, 4⟩, ⟨.Colon, 4, 5⟩, ⟨.Newline, 5, 6⟩, ⟨.Indent, 6, 7⟩,
      ⟨.KwIf, 7, 9⟩, ⟨.Name, 10, 11⟩, ⟨.Colon, 11, 12⟩, ⟨.Newline, 12, 13⟩,
      ⟨.Indent, 13, 15⟩, ⟨.Name, 15, 16⟩, ⟨.Newline, 16, 17⟩, ⟨.Dedent, 17, 17⟩,
      ⟨.Dedent, 17, 17⟩, ⟨.Name, 17, 18⟩, ⟨.Newline, 18, 19⟩, ⟨.EndOfFile, 19, 19⟩] := by
  decide +kernel

example : tokens (utf8_text "if x:\n  y") =
    .ok [⟨.KwIf, 0, 2⟩, ⟨.Name, 3, 4⟩, ⟨.Colon, 4, 5⟩, ⟨.Newline, 5, 6⟩, ⟨.Indent, 6, 8⟩,
      ⟨.Name, 8, 9⟩, ⟨.Newline, 9, 9⟩, ⟨.Dedent, 9, 9⟩, ⟨.EndOfFile, 9, 9⟩] := by
  decide +kernel

example : tokens (utf8_text "  x\n") =
    .ok [⟨.Indent, 0, 2⟩, ⟨.Name, 2, 3⟩, ⟨.Newline, 3, 4⟩, ⟨.Dedent, 4, 4⟩,
      ⟨.EndOfFile, 4, 4⟩] := by
  decide +kernel

example : tokens (utf8_text "if x:\n    y\n  z\n") =
    .error (.InconsistentDedent 14) := by
  decide +kernel

example : tokens (utf8_text "if x:\n\ty\n        z\n") =
    .error (.InconsistentTabs 17) := by
  decide +kernel

example : tokens (utf8_text "if x:\n        y\n\t z\n") =
    .error (.InconsistentTabs 18) := by
  decide +kernel

example : tokens (utf8_text "if x:\n \x0c y\n") =
    .ok [⟨.KwIf, 0, 2⟩, ⟨.Name, 3, 4⟩, ⟨.Colon, 4, 5⟩, ⟨.Newline, 5, 6⟩, ⟨.Indent, 6, 9⟩,
      ⟨.Name, 9, 10⟩, ⟨.Newline, 10, 11⟩, ⟨.Dedent, 11, 11⟩, ⟨.EndOfFile, 11, 11⟩] := by
  decide +kernel

example : tokens (utf8_text "if x:\n \\\n    y\n") =
    .ok [⟨.KwIf, 0, 2⟩, ⟨.Name, 3, 4⟩, ⟨.Colon, 4, 5⟩, ⟨.Newline, 5, 6⟩, ⟨.Indent, 9, 13⟩,
      ⟨.Name, 13, 14⟩, ⟨.Newline, 14, 15⟩, ⟨.Dedent, 15, 15⟩, ⟨.EndOfFile, 15, 15⟩] := by
  decide +kernel

example : tokens (utf8_text "x\n\n  # c\ny\n") =
    .ok [⟨.Name, 0, 1⟩, ⟨.Newline, 1, 2⟩, ⟨.NonLogicalNewline, 2, 3⟩, ⟨.Comment, 5, 8⟩,
      ⟨.NonLogicalNewline, 8, 9⟩, ⟨.Name, 9, 10⟩, ⟨.Newline, 10, 11⟩, ⟨.EndOfFile, 11, 11⟩] := by
  decide +kernel

example : tokens (utf8_text "if x:\n  y\n\n# c\n  z\n") =
    .ok [⟨.KwIf, 0, 2⟩, ⟨.Name, 3, 4⟩, ⟨.Colon, 4, 5⟩, ⟨.Newline, 5, 6⟩, ⟨.Indent, 6, 8⟩,
      ⟨.Name, 8, 9⟩, ⟨.Newline, 9, 10⟩, ⟨.NonLogicalNewline, 10, 11⟩, ⟨.Comment, 11, 14⟩,
      ⟨.NonLogicalNewline, 14, 15⟩, ⟨.Name, 17, 18⟩, ⟨.Newline, 18, 19⟩, ⟨.Dedent, 19, 19⟩,
      ⟨.EndOfFile, 19, 19⟩] := by
  decide +kernel

example : tokens (utf8_text "x = 1 + \\\n  2\n") =
    .ok [⟨.Name, 0, 1⟩, ⟨.Equal, 2, 3⟩, ⟨.Number, 4, 5⟩, ⟨.Plus, 6, 7⟩, ⟨.Number, 12, 13⟩,
      ⟨.Newline, 13, 14⟩, ⟨.EndOfFile, 14, 14⟩] := by
  decide +kernel

example : tokens (utf8_text "x \\ y") =
    .error (.UnexpectedByte 2) := by
  decide +kernel

example : tokens (utf8_text "x\\\r\ny") =
    .ok [⟨.Name, 0, 1⟩, ⟨.Name, 4, 5⟩, ⟨.Newline, 5, 5⟩, ⟨.EndOfFile, 5, 5⟩] := by
  decide +kernel

example : tokens (utf8_text "x\n\\\n\n") =
    .ok [⟨.Name, 0, 1⟩, ⟨.Newline, 1, 2⟩, ⟨.NonLogicalNewline, 4, 5⟩, ⟨.EndOfFile, 5, 5⟩] := by
  decide +kernel

example : tokens (utf8_text "(1,\n 2)\n") =
    .ok [⟨.Lpar, 0, 1⟩, ⟨.Number, 1, 2⟩, ⟨.Comma, 2, 3⟩, ⟨.NonLogicalNewline, 3, 4⟩,
      ⟨.Number, 5, 6⟩, ⟨.Rpar, 6, 7⟩, ⟨.Newline, 7, 8⟩, ⟨.EndOfFile, 8, 8⟩] := by
  decide +kernel

example : tokens (utf8_text "[\n# c\n]\n") =
    .ok [⟨.Lsqb, 0, 1⟩, ⟨.NonLogicalNewline, 1, 2⟩, ⟨.Comment, 2, 5⟩,
      ⟨.NonLogicalNewline, 5, 6⟩, ⟨.Rsqb, 6, 7⟩, ⟨.Newline, 7, 8⟩, ⟨.EndOfFile, 8, 8⟩] := by
  decide +kernel

example : tokens (utf8_text "(1,\n") =
    .error (.UnclosedBracket 4) := by
  decide +kernel

example : tokens (utf8_text "(]") =
    .error (.UnmatchedBracket 1) := by
  decide +kernel

example : tokens (utf8_text "x") =
    .ok [⟨.Name, 0, 1⟩, ⟨.Newline, 1, 1⟩, ⟨.EndOfFile, 1, 1⟩] := by
  decide +kernel

example : tokens (utf8_text "x\n# c") =
    .ok [⟨.Name, 0, 1⟩, ⟨.Newline, 1, 2⟩, ⟨.Comment, 2, 5⟩, ⟨.NonLogicalNewline, 5, 5⟩,
      ⟨.EndOfFile, 5, 5⟩] := by
  decide +kernel

example : tokens (utf8_text "x\\") =
    .error (.UnexpectedByte 1) := by
  decide +kernel

example : tokens (utf8_text "x\\\n") =
    .error (.UnexpectedByte 1) := by
  decide +kernel

example : tokens (utf8_text "x\n  ") =
    .ok [⟨.Name, 0, 1⟩, ⟨.Newline, 1, 2⟩, ⟨.NonLogicalNewline, 4, 4⟩, ⟨.EndOfFile, 4, 4⟩] := by
  decide +kernel

example : tokens (utf8_text "") =
    .ok [⟨.EndOfFile, 0, 0⟩] := by
  decide +kernel

example : tokens (utf8_text "x\r\ny\rz") =
    .ok [⟨.Name, 0, 1⟩, ⟨.Newline, 1, 3⟩, ⟨.Name, 3, 4⟩, ⟨.Newline, 4, 5⟩, ⟨.Name, 5, 6⟩,
      ⟨.Newline, 6, 6⟩, ⟨.EndOfFile, 6, 6⟩] := by
  decide +kernel

example : tokens (utf8_text "\uFEFFx\n") =
    .ok [⟨.ByteOrderMark, 0, 3⟩, ⟨.Name, 3, 4⟩, ⟨.Newline, 4, 5⟩, ⟨.EndOfFile, 5, 5⟩] := by
  decide +kernel

example : tokens (utf8_text "# coding: utf-8\nx\n") =
    .ok [⟨.Comment, 0, 15⟩, ⟨.NonLogicalNewline, 15, 16⟩, ⟨.Name, 16, 17⟩, ⟨.Newline, 17, 18⟩,
      ⟨.EndOfFile, 18, 18⟩] := by
  decide +kernel

example : tokens (utf8_text "#\n# coding=UTF8\n") =
    .ok [⟨.Comment, 0, 1⟩, ⟨.NonLogicalNewline, 1, 2⟩, ⟨.Comment, 2, 15⟩,
      ⟨.NonLogicalNewline, 15, 16⟩, ⟨.EndOfFile, 16, 16⟩] := by
  decide +kernel

example : encodings (utf8_text "# coding: cP65001\n") = none := by decide +kernel

example : encodings (utf8_text "# coding: U8\n") = none := by decide +kernel

example : encodings (utf8_text "# coding: UTF\n") = none := by decide +kernel

example : encodings (utf8_text "# coding: -uTf__8__siG-\x2D\n") = none := by decide +kernel

example : encodings (utf8_text "# coding: UTF8.ucs2\n") = none := by decide +kernel

example : encodings (utf8_text "# coding: UTF8_UCS4\n") = none := by decide +kernel

example : encodings (utf8_text "# coding: UTF8.UCS3\n") =
    some (.UnsupportedEncoding 10) := by decide +kernel

example : encodings (utf8_text "# coding: utf8-sig\n") =
    some (.UnsupportedEncoding 10) := by decide +kernel

example : encodings (utf8_text "\uFEFF# coding: cp65001\n") =
    some (.UnsupportedEncoding 13) := by decide +kernel

example : tokens (utf8_text "# coding: latin-1\n") =
    .error (.UnsupportedEncoding 10) := by
  decide +kernel

example : tokens (utf8_text "\uFEFF# coding: utf8\n") =
    .error (.UnsupportedEncoding 13) := by
  decide +kernel

example : tokens (utf8_text "x\n# coding: latin-1\n") =
    .ok [⟨.Name, 0, 1⟩, ⟨.Newline, 1, 2⟩, ⟨.Comment, 2, 19⟩, ⟨.NonLogicalNewline, 19, 20⟩,
      ⟨.EndOfFile, 20, 20⟩] := by
  decide +kernel

example : tokens (utf8_text "x\x00") =
    .error (.NullByte 1) := by
  decide +kernel

example : tokens (utf8_text "x\n" ++ [0xFF]) =
    .error (.UnexpectedByte 2) := by
  decide +kernel

example : tokens (utf8_text "é = 1\n") =
    .ok [⟨.Name, 0, 2⟩, ⟨.Equal, 3, 4⟩, ⟨.Number, 5, 6⟩, ⟨.Newline, 6, 7⟩, ⟨.EndOfFile, 7, 7⟩] := by
  decide +kernel

example : tokens (utf8_text "f'{x}'\n") =
    .ok [⟨.FstringStart, 0, 2⟩, ⟨.Lbrace, 2, 3⟩, ⟨.Name, 3, 4⟩, ⟨.Rbrace, 4, 5⟩,
      ⟨.FstringEnd, 5, 6⟩, ⟨.Newline, 6, 7⟩, ⟨.EndOfFile, 7, 7⟩] := by
  decide +kernel

example : tokens (utf8_text "if a:\n  f'''{\nb}'''\n") =
    .ok [⟨.KwIf, 0, 2⟩, ⟨.Name, 3, 4⟩, ⟨.Colon, 4, 5⟩, ⟨.Newline, 5, 6⟩, ⟨.Indent, 6, 8⟩,
      ⟨.FstringStart, 8, 12⟩, ⟨.Lbrace, 12, 13⟩, ⟨.NonLogicalNewline, 13, 14⟩,
      ⟨.Name, 14, 15⟩, ⟨.Rbrace, 15, 16⟩, ⟨.FstringEnd, 16, 19⟩, ⟨.Newline, 19, 20⟩,
      ⟨.Dedent, 20, 20⟩, ⟨.EndOfFile, 20, 20⟩] := by
  decide +kernel

example : (indentation ((List.range 99).reverse.map fun k => ⟨k, k⟩) ⟨5, 0, ⟨100, 100⟩, 0⟩).map Prod.fst =
    .ok [⟨.Indent, 0, 5⟩] := by
  decide +kernel

example : (indentation ((List.range 100).reverse.map fun k => ⟨k, k⟩) ⟨5, 0, ⟨100, 100⟩, 0⟩).map Prod.fst =
    .error (.TooManyIndentLevels 5) := by
  decide +kernel

example : (leading_whitespace (ascii " x") 2 ⟨0, 0, ⟨MAX_COLUMN, MAX_COLUMN⟩, 0⟩).map (·.column) =
    .ok ⟨MAX_COLUMN + 1, MAX_COLUMN + 1⟩ := by
  decide +kernel

example : (leading_whitespace (ascii "  x") 3 ⟨0, 0, ⟨MAX_COLUMN, MAX_COLUMN⟩, 0⟩).map (·.column) =
    .error (.IndentTooWide 1) := by
  decide +kernel

end Spec.Lexical.Examples
