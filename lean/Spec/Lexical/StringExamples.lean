import Spec.Lexical.Names
import Spec.Lexical.Numbers
import Spec.Lexical.FStrings

namespace Spec.Lexical.Examples

open Spec.Lexical

def code_token (st : Stack) (s : List Nat) (i : Nat) : Except LexError (Tok × Stack) :=
  if starts_quoted s i then quoted st s i
  else if (s.drop i).head?.any fun b => name_start b || 0x80 ≤ b then (identifiers s i).map (·, st)
  else if (s.drop i).head?.any (between '0' '9') then (numbers s i).map (·, st)
  else operators_in st s i

def at_end (st : Stack) (i : Nat) : Except LexError (List Tok) :=
  match open_string_at_end st with
  | some e => .error e
  | none => if 0 < depth st then .error (.UnclosedBracket i) else .ok []

def one_line (s : List Nat) : Nat → Stack → Nat → Except LexError (List Tok)
  | 0, st, i => at_end st i
  | fuel + 1, st, i =>
    if s.length ≤ i then at_end st i
    else if (text_mode st).isNone && s[i]? == some 32 then one_line s fuel st (i + 1)
    else
      let next := match text_mode st with
        | some m => interpolated_text st m s i
        | none => code_token st s i
      match next with
      | .error e => .error e
      | .ok (t, st') => (one_line s fuel st' t.stop).map (t :: ·)

def line (text : String) : Except LexError (List Tok) :=
  one_line (utf8_text text) ((utf8_text text).length + 1) [] 0

example : strings (utf8_text "'abc'") 0 = .ok ⟨.String, 0, 5⟩ := by decide +kernel

example : strings (utf8_text "\"a'b\"") 0 = .ok ⟨.String, 0, 5⟩ := by decide +kernel

example : strings (utf8_text "'a\\'b'") 0 = .ok ⟨.String, 0, 6⟩ := by decide +kernel

example : strings (utf8_text "''") 0 = .ok ⟨.String, 0, 2⟩ := by decide +kernel

example : strings (utf8_text "'''a'b''c'''") 0 = .ok ⟨.String, 0, 12⟩ := by decide +kernel

example : strings (utf8_text "\"\"\"x\ny\"\"\"") 0 = .ok ⟨.String, 0, 9⟩ := by decide +kernel

example : strings (utf8_text "''''''") 0 = .ok ⟨.String, 0, 6⟩ := by decide +kernel

example : strings (utf8_text "'''a'''''") 0 = .ok ⟨.String, 0, 7⟩ := by decide +kernel

example : strings (utf8_text "u'x'") 0 = .ok ⟨.String, 0, 4⟩ := by decide +kernel

example : strings (utf8_text "R'\\d'") 0 = .ok ⟨.String, 0, 5⟩ := by decide +kernel

example : strings (utf8_text "r'\\''") 0 = .ok ⟨.String, 0, 5⟩ := by decide +kernel

example : strings (utf8_text "b'abc'") 0 = .ok ⟨.String, 0, 6⟩ := by decide +kernel

example : strings (utf8_text "Br\"x\"") 0 = .ok ⟨.String, 0, 5⟩ := by decide +kernel

example : strings (utf8_text "rb'\\x00'") 0 = .ok ⟨.String, 0, 8⟩ := by decide +kernel

example : strings (utf8_text "'é'") 0 = .ok ⟨.String, 0, 4⟩ := by decide +kernel

example : strings (utf8_text "'a\\\nb'") 0 = .ok ⟨.String, 0, 6⟩ := by decide +kernel

example : strings (utf8_text "'a\\\r\nb'") 0 = .ok ⟨.String, 0, 7⟩ := by decide +kernel

example : strings (utf8_text "r'\\'") 0 = .error (.UnexpectedByte 1) := by decide +kernel

example : strings (utf8_text "'a\nb'") 0 = .error (.UnexpectedByte 0) := by decide +kernel

example : strings (utf8_text "'a\rb'") 0 = .error (.UnexpectedByte 0) := by decide +kernel

example : strings (utf8_text "'abc") 0 = .error (.UnexpectedByte 0) := by decide +kernel

example : strings (utf8_text "'''abc''") 0 = .error (.UnexpectedByte 0) := by decide +kernel

example : strings (utf8_text "'\\") 0 = .error (.UnexpectedByte 0) := by decide +kernel

example : strings (utf8_text "ub''") 0 = .error (.UnexpectedByte 0) := by decide +kernel

example : strings (utf8_text "Ur''") 0 = .error (.UnexpectedByte 0) := by decide +kernel

example : strings (utf8_text "bru''") 0 = .error (.UnexpectedByte 0) := by decide +kernel

example : strings (utf8_text "b'é'") 0 = .error (.UnexpectedByte 2) := by decide +kernel

example : strings (utf8_text "b'é\n'") 0 = .error (.UnexpectedByte 2) := by decide +kernel

example : strings (utf8_text "b'\né'") 0 = .error (.UnexpectedByte 1) := by decide +kernel

example : strings [0x27, 0xff, 0x27] 0 = .error (.UnexpectedByte 1) := by decide +kernel

example : strings [0x27, 0x5c, 0xff, 0x27] 0 = .error (.UnexpectedByte 2) := by decide +kernel

example : strings [0x27, 0xc3, 0x27] 0 = .error (.UnexpectedByte 1) := by decide +kernel

example : strings [0x62, 0x27, 0xc3, 0x27] 0 = .error (.UnexpectedByte 2) := by decide +kernel

example : line "rbr''" = .ok [⟨.Name, 0, 3⟩, ⟨.String, 3, 5⟩] := by decide +kernel

example : line "bb''" = .ok [⟨.Name, 0, 2⟩, ⟨.String, 2, 4⟩] := by decide +kernel

example : line "rb" = .ok [⟨.Name, 0, 2⟩] := by decide +kernel

example : line "'''a'''''" = .ok [⟨.String, 0, 7⟩, ⟨.String, 7, 9⟩] := by decide +kernel

example : line "u'x' Br'y' rB\"z\"" = .ok [⟨.String, 0, 4⟩, ⟨.String, 5, 10⟩, ⟨.String, 11, 16⟩] := by
  decide +kernel

example : line "'a' f'{x}'" = .ok [⟨.String, 0, 3⟩, ⟨.FstringStart, 4, 6⟩, ⟨.Lbrace, 6, 7⟩, ⟨.Name, 7, 8⟩,
    ⟨.Rbrace, 8, 9⟩, ⟨.FstringEnd, 9, 10⟩] := by decide +kernel

example : line "f'{x}'" = .ok [⟨.FstringStart, 0, 2⟩, ⟨.Lbrace, 2, 3⟩, ⟨.Name, 3, 4⟩, ⟨.Rbrace, 4, 5⟩,
    ⟨.FstringEnd, 5, 6⟩] := by decide +kernel

example : line "f'a{x}b'" = .ok [⟨.FstringStart, 0, 2⟩, ⟨.FstringMiddle, 2, 3⟩, ⟨.Lbrace, 3, 4⟩,
    ⟨.Name, 4, 5⟩, ⟨.Rbrace, 5, 6⟩, ⟨.FstringMiddle, 6, 7⟩, ⟨.FstringEnd, 7, 8⟩] := by decide +kernel

example : line "F\"{x!r}\"" = .ok [⟨.FstringStart, 0, 2⟩, ⟨.Lbrace, 2, 3⟩, ⟨.Name, 3, 4⟩,
    ⟨.Exclamation, 4, 5⟩, ⟨.Name, 5, 6⟩, ⟨.Rbrace, 6, 7⟩, ⟨.FstringEnd, 7, 8⟩] := by decide +kernel

example : line "f'{x=}'" = .ok [⟨.FstringStart, 0, 2⟩, ⟨.Lbrace, 2, 3⟩, ⟨.Name, 3, 4⟩, ⟨.Equal, 4, 5⟩,
    ⟨.Rbrace, 5, 6⟩, ⟨.FstringEnd, 6, 7⟩] := by decide +kernel

example : line "f'{x = !r:>10}'" = .ok [⟨.FstringStart, 0, 2⟩, ⟨.Lbrace, 2, 3⟩, ⟨.Name, 3, 4⟩,
    ⟨.Equal, 5, 6⟩, ⟨.Exclamation, 7, 8⟩, ⟨.Name, 8, 9⟩, ⟨.Colon, 9, 10⟩, ⟨.FstringMiddle, 10, 13⟩,
    ⟨.Rbrace, 13, 14⟩, ⟨.FstringEnd, 14, 15⟩] := by decide +kernel

example : line "f'{!}'" = .ok [⟨.FstringStart, 0, 2⟩, ⟨.Lbrace, 2, 3⟩, ⟨.Exclamation, 3, 4⟩,
    ⟨.Rbrace, 4, 5⟩, ⟨.FstringEnd, 5, 6⟩] := by decide +kernel

example : line "f'{a!=b}'" = .ok [⟨.FstringStart, 0, 2⟩, ⟨.Lbrace, 2, 3⟩, ⟨.Name, 3, 4⟩,
    ⟨.NotEqual, 4, 6⟩, ⟨.Name, 6, 7⟩, ⟨.Rbrace, 7, 8⟩, ⟨.FstringEnd, 8, 9⟩] := by decide +kernel

example : line "f'{x:=10}'" = .ok [⟨.FstringStart, 0, 2⟩, ⟨.Lbrace, 2, 3⟩, ⟨.Name, 3, 4⟩,
    ⟨.Colon, 4, 5⟩, ⟨.FstringMiddle, 5, 8⟩, ⟨.Rbrace, 8, 9⟩, ⟨.FstringEnd, 9, 10⟩] := by decide +kernel

example : line "f'{(x:=10)}'" = .ok [⟨.FstringStart, 0, 2⟩, ⟨.Lbrace, 2, 3⟩, ⟨.Lpar, 3, 4⟩,
    ⟨.Name, 4, 5⟩, ⟨.ColonEqual, 5, 7⟩, ⟨.Number, 7, 9⟩, ⟨.Rpar, 9, 10⟩, ⟨.Rbrace, 10, 11⟩,
    ⟨.FstringEnd, 11, 12⟩] := by decide +kernel

example : line "f'{a[1:2]}'" = .ok [⟨.FstringStart, 0, 2⟩, ⟨.Lbrace, 2, 3⟩, ⟨.Name, 3, 4⟩,
    ⟨.Lsqb, 4, 5⟩, ⟨.Number, 5, 6⟩, ⟨.Colon, 6, 7⟩, ⟨.Number, 7, 8⟩, ⟨.Rsqb, 8, 9⟩, ⟨.Rbrace, 9, 10⟩,
    ⟨.FstringEnd, 10, 11⟩] := by decide +kernel

example : line "f'{{x}}'" = .ok [⟨.FstringStart, 0, 2⟩, ⟨.FstringMiddle, 2, 7⟩, ⟨.FstringEnd, 7, 8⟩] := by
  decide +kernel

example : line "f'{'a'}'" = .ok [⟨.FstringStart, 0, 2⟩, ⟨.Lbrace, 2, 3⟩, ⟨.String, 3, 6⟩,
    ⟨.Rbrace, 6, 7⟩, ⟨.FstringEnd, 7, 8⟩] := by decide +kernel

example : line "f\"{f\"{x}\"}\"" = .ok [⟨.FstringStart, 0, 2⟩, ⟨.Lbrace, 2, 3⟩, ⟨.FstringStart, 3, 5⟩,
    ⟨.Lbrace, 5, 6⟩, ⟨.Name, 6, 7⟩, ⟨.Rbrace, 7, 8⟩, ⟨.FstringEnd, 8, 9⟩, ⟨.Rbrace, 9, 10⟩,
    ⟨.FstringEnd, 10, 11⟩] := by decide +kernel

example : line "f'''a\nb{x}'''" = .ok [⟨.FstringStart, 0, 4⟩, ⟨.FstringMiddle, 4, 7⟩, ⟨.Lbrace, 7, 8⟩,
    ⟨.Name, 8, 9⟩, ⟨.Rbrace, 9, 10⟩, ⟨.FstringEnd, 10, 13⟩] := by decide +kernel

example : line "f'''a''b'''" = .ok [⟨.FstringStart, 0, 4⟩, ⟨.FstringMiddle, 4, 8⟩, ⟨.FstringEnd, 8, 11⟩] := by
  decide +kernel

example : line "f'\\{x}'" = .ok [⟨.FstringStart, 0, 2⟩, ⟨.FstringMiddle, 2, 3⟩, ⟨.Lbrace, 3, 4⟩,
    ⟨.Name, 4, 5⟩, ⟨.Rbrace, 5, 6⟩, ⟨.FstringEnd, 6, 7⟩] := by decide +kernel

example : line "rf'\\{x}'" = .ok [⟨.FstringStart, 0, 3⟩, ⟨.FstringMiddle, 3, 4⟩, ⟨.Lbrace, 4, 5⟩,
    ⟨.Name, 5, 6⟩, ⟨.Rbrace, 6, 7⟩, ⟨.FstringEnd, 7, 8⟩] := by decide +kernel

example : line "f'\\N{BULLET} {x}'" = .ok [⟨.FstringStart, 0, 2⟩, ⟨.FstringMiddle, 2, 13⟩,
    ⟨.Lbrace, 13, 14⟩, ⟨.Name, 14, 15⟩, ⟨.Rbrace, 15, 16⟩, ⟨.FstringEnd, 16, 17⟩] := by decide +kernel

example : line "rf'\\N{x}'" = .ok [⟨.FstringStart, 0, 3⟩, ⟨.FstringMiddle, 3, 5⟩, ⟨.Lbrace, 5, 6⟩,
    ⟨.Name, 6, 7⟩, ⟨.Rbrace, 7, 8⟩, ⟨.FstringEnd, 8, 9⟩] := by decide +kernel

example : line "f'{x:>{width}.{p}f}'" = .ok [⟨.FstringStart, 0, 2⟩, ⟨.Lbrace, 2, 3⟩, ⟨.Name, 3, 4⟩,
    ⟨.Colon, 4, 5⟩, ⟨.FstringMiddle, 5, 6⟩, ⟨.Lbrace, 6, 7⟩, ⟨.Name, 7, 12⟩, ⟨.Rbrace, 12, 13⟩,
    ⟨.FstringMiddle, 13, 14⟩, ⟨.Lbrace, 14, 15⟩, ⟨.Name, 15, 16⟩, ⟨.Rbrace, 16, 17⟩,
    ⟨.FstringMiddle, 17, 18⟩, ⟨.Rbrace, 18, 19⟩, ⟨.FstringEnd, 19, 20⟩] := by decide +kernel

example : line "f'{x:{y:{z}}}'" = .ok [⟨.FstringStart, 0, 2⟩, ⟨.Lbrace, 2, 3⟩, ⟨.Name, 3, 4⟩,
    ⟨.Colon, 4, 5⟩, ⟨.Lbrace, 5, 6⟩, ⟨.Name, 6, 7⟩, ⟨.Colon, 7, 8⟩, ⟨.Lbrace, 8, 9⟩, ⟨.Name, 9, 10⟩,
    ⟨.Rbrace, 10, 11⟩, ⟨.Rbrace, 11, 12⟩, ⟨.Rbrace, 12, 13⟩, ⟨.FstringEnd, 13, 14⟩] := by decide +kernel

example : line "f'{x:{y}a{{b}'" = .ok [⟨.FstringStart, 0, 2⟩, ⟨.Lbrace, 2, 3⟩, ⟨.Name, 3, 4⟩,
    ⟨.Colon, 4, 5⟩, ⟨.Lbrace, 5, 6⟩, ⟨.Name, 6, 7⟩, ⟨.Rbrace, 7, 8⟩, ⟨.FstringMiddle, 8, 12⟩,
    ⟨.Rbrace, 12, 13⟩, ⟨.FstringEnd, 13, 14⟩] := by decide +kernel

example : line "t'{x}'" = .ok [⟨.TstringStart, 0, 2⟩, ⟨.Lbrace, 2, 3⟩, ⟨.Name, 3, 4⟩, ⟨.Rbrace, 4, 5⟩,
    ⟨.TstringEnd, 5, 6⟩] := by decide +kernel

example : line "Tr'{x!r:>{w}}'" = .ok [⟨.TstringStart, 0, 3⟩, ⟨.Lbrace, 3, 4⟩, ⟨.Name, 4, 5⟩,
    ⟨.Exclamation, 5, 6⟩, ⟨.Name, 6, 7⟩, ⟨.Colon, 7, 8⟩, ⟨.TstringMiddle, 8, 9⟩, ⟨.Lbrace, 9, 10⟩,
    ⟨.Name, 10, 11⟩, ⟨.Rbrace, 11, 12⟩, ⟨.Rbrace, 12, 13⟩, ⟨.TstringEnd, 13, 14⟩] := by decide +kernel

example : line "f'{x:{{b}'" = .error (.UnexpectedByte 9) := by decide +kernel

example : line "f'{x:{y}a{{b}}c}'" = .error (.UnexpectedByte 13) := by decide +kernel

example : line "f'}'" = .error (.UnexpectedByte 2) := by decide +kernel

example : line "f'{x:{y:{z:{w}}}}'" = .error (.TooManyNestedFields 11) := by decide +kernel

example : line "f'{)}'" = .error (.UnmatchedBracket 3) := by decide +kernel

example : line "f'{x:'}" = .error (.UnexpectedByte 5) := by decide +kernel

example : line "f'{x'" = .error (.UnexpectedByte 4) := by decide +kernel

example : line "f'{x:{y'" = .error (.UnexpectedByte 7) := by decide +kernel

example : line "f'abc" = .error (.UnexpectedByte 1) := by decide +kernel

example : line "f'a\nb'" = .error (.UnexpectedByte 1) := by decide +kernel

example : line "f'{x:a\nb}'" = .error (.UnexpectedByte 6) := by decide +kernel

example : line "f'{x:{y}a\nb}'" = .error (.UnexpectedByte 9) := by decide +kernel

example : line "fb''" = .error (.UnexpectedByte 0) := by decide +kernel

example : line "tf''" = .error (.UnexpectedByte 0) := by decide +kernel

example : line "!" = .error (.UnexpectedByte 0) := by decide +kernel

def plain : Interpolated := ⟨false, false, ⟨39, false⟩, 1⟩

example : quoted [] (ascii "rf'''") 0 =
    .ok (⟨.FstringStart, 0, 5⟩, [.string ⟨false, true, ⟨39, true⟩, 2⟩]) := by decide +kernel

example : quoted (List.replicate 148 (.string plain)) (ascii "t''") 0 =
    .ok (⟨.TstringStart, 0, 2⟩, .string ⟨true, false, ⟨39, false⟩, 1⟩ :: List.replicate 148 (.string plain)) := by
  decide +kernel

example : quoted (List.replicate 149 (.string plain)) (ascii "t''") 0 = .error (.TooManyNestedStrings 0) := by
  decide +kernel

example : operators_in (List.replicate 199 (.bracket .Rpar)) (ascii "[") 0 =
    .ok (⟨.Lsqb, 0, 1⟩, .bracket .Rsqb :: List.replicate 199 (.bracket .Rpar)) := by decide +kernel

example : operators_in (List.replicate 200 (.bracket .Rpar)) (ascii "[") 0 =
    .error (.TooManyNestedBrackets 0) := by decide +kernel

example : operators_in [.field .expression, .string plain] (ascii ":=") 0 =
    .ok (⟨.Colon, 0, 1⟩, [.field .format_spec, .string plain]) := by decide +kernel

example : operators_in [.bracket .Rpar, .field .expression, .string plain] (ascii ":=") 0 =
    .ok (⟨.ColonEqual, 0, 2⟩, [.bracket .Rpar, .field .expression, .string plain]) := by decide +kernel

example : operators_in [.field .expression, .string plain] (ascii "!r") 0 =
    .ok (⟨.Exclamation, 0, 1⟩, [.field .expression, .string plain]) := by decide +kernel

example : operators_in [.field .expression, .string plain] (ascii ")") 0 = .error (.UnmatchedBracket 0) := by
  decide +kernel

example : operators_in [.field .expression, .field .resumed_format_spec, .string plain] (ascii "}") 0 =
    .ok (⟨.Rbrace, 0, 1⟩, [.field .resumed_format_spec, .string plain]) := by decide +kernel

example : interpolated_text [.field .format_spec, .string plain] ⟨plain, true, true⟩ (ascii "{") 0 =
    .ok (⟨.Lbrace, 0, 1⟩, [.field .expression, .field .resumed_format_spec, .string plain]) := by
  decide +kernel

example : interpolated_text [.field .format_spec, .field .resumed_format_spec, .field .resumed_format_spec,
    .string plain] ⟨plain, true, true⟩ (ascii "{") 0 = .error (.TooManyNestedFields 0) := by decide +kernel

example : interpolated_text [.string plain] ⟨plain, false, false⟩ (ascii "{{}}'") 0 =
    .ok (⟨.FstringMiddle, 0, 4⟩, [.string plain]) := by decide +kernel

example : open_string_at_end [.field .expression, .string plain] = some (.UnexpectedByte 1) := by decide

end Spec.Lexical.Examples
