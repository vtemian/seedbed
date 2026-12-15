import Spec.Checks
import Spec.Lexical.Tokens

namespace Spec.CheckExamples

open Spec

def verdict (s : String) : Option (Option CheckError) :=
  let src := Lexical.utf8_text s
  match Lexical.tokens src with
  | .error _ => none
  | .ok raw =>
    match parseFile src raw 200 with
    | some (.matched (.node n) _) => some (check src (raw.filter isSignificant) n)
    | _ => none

def ones (n : Nat) : List Nat := List.replicate n 49

def verdictNumber (lit : List Nat) : Option CheckError :=
  let src := Lexical.utf8_text "x = " ++ lit
  let stop := 4 + lit.length
  check src [⟨.Name, 0, 1⟩, ⟨.Equal, 2, 3⟩, ⟨.Number, 4, stop⟩, ⟨.Newline, stop, stop + 1⟩,
    ⟨.EndOfFile, stop + 1, stop + 1⟩] (.module [])

example : verdict "b'a' 'b'\n" = some (some .mixedBytes) := by decide +kernel
example : verdict "'a' b'b'\n" = some (some .mixedBytes) := by decide +kernel
example : verdict "x = 'a' f'{y}' b'c'\n" = some (some .mixedBytes) := by decide +kernel
example : verdict "x = b'a' f'{y}'\n" = some (some .mixedBytes) := by decide +kernel
example : verdict "f('a' b'b')\n" = some (some .mixedBytes) := by decide +kernel
example : verdict "match x:\n    case 'a' b'b':\n        pass\n" = some (some .mixedBytes) := by decide +kernel
example : verdict "match x:\n    case {b'a' 'b': 1}:\n        pass\n" = some (some .mixedBytes) := by decide +kernel
example : verdict "f'{b\"x\" \"y\"}'\n" = some (some .mixedBytes) := by decide +kernel
example : verdict "x = (b'a'\n     'b')\n" = some (some .mixedBytes) := by decide +kernel
example : verdict "x = rb'a' r'b'\n" = some (some .mixedBytes) := by decide +kernel
example : verdict "f'{x:{b\"a\" \"b\"}}'\n" = some (some .mixedBytes) := by decide +kernel
example : verdict "'a' 'b'\n" = some none := by decide +kernel
example : verdict "b'a' b'b'\n" = some none := by decide +kernel
example : verdict "'a' f'{x}'\n" = some none := by decide +kernel
example : verdict "f'{b\"x\"}' 'a'\n" = some none := by decide +kernel
example : verdict "f'{x}' f'{y}'\n" = some none := by decide +kernel
example : verdict "b'a' rb'b'\n" = some none := by decide +kernel
example : verdict "x = ('a'\n     'b')\n" = some none := by decide +kernel
example : verdict "b'a' + 'b'\n" = some none := by decide +kernel
example : verdict "f'{b\"x\" b\"y\"}'\n" = some none := by decide +kernel
example : verdict "t'{x}' t'{y}'\n" = some none := by decide +kernel
example : verdict "'a' r'b' u'c'\n" = some none := by decide +kernel
example : verdict "match x:\n    case b'a' b'b':\n        pass\n" = some none := by decide +kernel
example : verdict "match x:\n    case {b'a': 1, 'b': 2}:\n        pass\n" = some none := by decide +kernel
example : verdict "'a' f'{b\"x\"}' 'b'\n" = some none := by decide +kernel
example : verdict "f'{x!z}'\n" = some (some .conversion) := by decide +kernel
example : verdict "f'{x!rs}'\n" = some (some .conversion) := by decide +kernel
example : verdict "f'{x! r}'\n" = some (some .conversion) := by decide +kernel
example : verdict "f'{ x ! r }'\n" = some (some .conversion) := by decide +kernel
example : verdict "f'{x=!z}'\n" = some (some .conversion) := by decide +kernel
example : verdict "f'{x:{y!z}}'\n" = some (some .conversion) := by decide +kernel
example : verdict "t'{x!z}'\n" = some (some .conversion) := by decide +kernel
example : verdict "t'{x! r}'\n" = some (some .conversion) := by decide +kernel
example : verdict "f'{x!R}'\n" = some (some .conversion) := by decide +kernel
example : verdict "f'{x!r}'\n" = some none := by decide +kernel
example : verdict "f'{x!s}'\n" = some none := by decide +kernel
example : verdict "f'{x!a}'\n" = some none := by decide +kernel
example : verdict "f'{x=!r}'\n" = some none := by decide +kernel
example : verdict "f'{x:{y!s}}'\n" = some none := by decide +kernel
example : verdict "f'{x != y}'\n" = some none := by decide +kernel
example : verdict "f'{x!=y}'\n" = some none := by decide +kernel
example : verdict "f'{x!r}{y!a}'\n" = some none := by decide +kernel
example : verdict "1 < 2 != 3\n" = some none := by decide +kernel
example : verdict "x = 1_000\n" = some none := by decide +kernel
example : verdict "x = 0x_ff\n" = some none := by decide +kernel
example : verdict "f'{x!r}' != 1\n" = some none := by decide +kernel

example : verdictNumber (ones 4300) = none := by decide +kernel
example : verdictNumber (ones 4301) = (some .intTooLong) := by decide +kernel
example : verdictNumber (List.replicate 4301 48) = none := by decide +kernel
example : verdictNumber (ones 4301 ++ Lexical.utf8_text ".0") = none := by decide +kernel
example : verdictNumber (ones 4301 ++ Lexical.utf8_text "e0") = none := by decide +kernel
example : verdictNumber (ones 4301 ++ Lexical.utf8_text "j") = none := by decide +kernel
example : verdictNumber (Lexical.utf8_text "0x" ++ List.replicate 4301 102) = none := by decide +kernel
example : verdictNumber (Lexical.utf8_text "0b" ++ ones 4301) = none := by decide +kernel
example : verdictNumber (Lexical.utf8_text "0o" ++ List.replicate 4301 55) = none := by decide +kernel
example : verdictNumber ((List.replicate 4300 (Lexical.utf8_text "1_")).flatten ++ ones 1) = (some .intTooLong) := by decide +kernel
example : verdictNumber ((List.replicate 4299 (Lexical.utf8_text "1_")).flatten ++ ones 1) = none := by decide +kernel
example : verdictNumber (List.replicate 5000 57) = (some .intTooLong) := by decide +kernel
example : verdictNumber (ones 4301 ++ Lexical.utf8_text "_0") = (some .intTooLong) := by decide +kernel

def verdictToks (src : String) (toks : List Tok) : Option CheckError :=
  check (Lexical.utf8_text src) toks (.module [])

example : verdictToks "\\x" [⟨.FstringEnd, 0, 0⟩, ⟨.FstringMiddle, 0, 2⟩] = some .escape := by
  decide +kernel

example : verdictToks "rf'\\x{x}'" [⟨.FstringStart, 0, 3⟩, ⟨.FstringMiddle, 3, 5⟩, ⟨.FstringEnd, 8, 9⟩]
    = none := by
  decide +kernel

example : verdictToks "f'{x!" [⟨.FstringStart, 0, 2⟩, ⟨.Lbrace, 2, 3⟩, ⟨.Name, 3, 4⟩, ⟨.Exclamation, 4, 5⟩]
    = some .conversion := by
  decide +kernel

example : verdictToks "b'a'" [⟨.String, 0, 4⟩] = none := by
  decide +kernel

example : verdictToks "b'a' ''" [⟨.String, 0, 4⟩, ⟨.String, 5, 7⟩] = some .mixedBytes := by
  decide +kernel

example : verdictToks "b'a' ''" [⟨.String, 0, 4⟩, ⟨.Plus, 5, 6⟩, ⟨.String, 5, 7⟩] = none := by
  decide +kernel

example : verdictToks "x = t'{y}' b'c'\n" [⟨.Name, 0, 1⟩, ⟨.Equal, 2, 3⟩, ⟨.TstringStart, 4, 6⟩,
    ⟨.Lbrace, 6, 7⟩, ⟨.Name, 7, 8⟩, ⟨.Rbrace, 8, 9⟩, ⟨.TstringEnd, 9, 10⟩, ⟨.String, 11, 15⟩,
    ⟨.Newline, 15, 16⟩, ⟨.EndOfFile, 16, 16⟩] = some .mixedBytes := by
  decide +kernel

example : verdictToks "f'{x!}'\n" [⟨.FstringStart, 0, 2⟩, ⟨.Lbrace, 2, 3⟩, ⟨.Name, 3, 4⟩,
    ⟨.Exclamation, 4, 5⟩, ⟨.Rbrace, 5, 6⟩, ⟨.FstringEnd, 6, 7⟩, ⟨.Newline, 7, 8⟩,
    ⟨.EndOfFile, 8, 8⟩] = some .conversion := by
  decide +kernel

example : check [] [] (.module []) = none := by
  decide +kernel

example : check (Lexical.utf8_text "'a'\nfrom __future__ import nope\n") []
    (.module [.expr (.constant .Str ⟨0, 3⟩) ⟨0, 3⟩,
      .importFrom (some ⟨9, 19⟩) [.importAlias ⟨27, 31⟩ none ⟨27, 31⟩] 0 ⟨4, 31⟩])
    = some .futureFeature := by
  decide +kernel

example : check (Lexical.utf8_text "match x:\n case 1 + 2: pass") []
    (.module [.matchStmt (.name .Load ⟨6, 7⟩) [.matchCase (.matchValue (.binOp (.constant .Number ⟨16, 17⟩) .Add (.constant .Number ⟨20, 21⟩) ⟨16, 21⟩) ⟨16, 21⟩) none [.pass ⟨23, 27⟩] ⟨11, 27⟩] ⟨0, 27⟩])
    = some .complexPart := by
  decide +kernel

end Spec.CheckExamples
