import Spec.Actions

namespace Spec.Examples

open Spec

def lex (ts : List (TokenKind × Nat × Nat)) : List Tok :=
  ts.map fun (k, s, e) => ⟨k, s, e⟩

def check (src : String) (ts : List (TokenKind × Nat × Nat)) : Option (Outcome Value) :=
  parseFile noMatchStubs (Body.word src) (lex ts) 1000

example : (match check "pass" [(.KwPass, 0, 4), (.Newline, 4, 4), (.EndOfFile, 4, 4)] with
    | some (.matched (.node (.module [.pass ⟨0, 4⟩])) 3) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "x" [(.Name, 0, 1), (.Newline, 1, 1), (.EndOfFile, 1, 1)] with
    | some (.matched (.node (.module [.expr (.name .Load ⟨0, 1⟩) ⟨0, 1⟩])) 3) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "" [(.EndOfFile, 0, 0)] with
    | some (.matched (.node (.module [])) 1) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "raise" [(.KwRaise, 0, 5), (.Newline, 5, 5), (.EndOfFile, 5, 5)] with
    | some (.matched (.node (.module [.raise none none ⟨0, 5⟩])) 3) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "1 + 2 * 3" [(.Number, 0, 1), (.Plus, 2, 3), (.Number, 4, 5), (.Star, 6, 7), (.Number, 8, 9), (.Newline, 9, 9), (.EndOfFile, 9, 9)] with
    | some (.matched (.node (.module [.expr (.binOp (.constant .Number ⟨0, 1⟩) .Add (.binOp (.constant .Number ⟨4, 5⟩) .Mult (.constant .Number ⟨8, 9⟩) ⟨4, 9⟩) ⟨0, 9⟩) ⟨0, 9⟩])) 7) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "a - b - c" [(.Name, 0, 1), (.Minus, 2, 3), (.Name, 4, 5), (.Minus, 6, 7), (.Name, 8, 9), (.Newline, 9, 9), (.EndOfFile, 9, 9)] with
    | some (.matched (.node (.module [.expr (.binOp (.binOp (.name .Load ⟨0, 1⟩) .Sub (.name .Load ⟨4, 5⟩) ⟨0, 5⟩) .Sub (.name .Load ⟨8, 9⟩) ⟨0, 9⟩) ⟨0, 9⟩])) 7) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "2 ** 3 ** 2" [(.Number, 0, 1), (.DoubleStar, 2, 4), (.Number, 5, 6), (.DoubleStar, 7, 9), (.Number, 10, 11), (.Newline, 11, 11), (.EndOfFile, 11, 11)] with
    | some (.matched (.node (.module [.expr (.binOp (.constant .Number ⟨0, 1⟩) .Pow (.binOp (.constant .Number ⟨5, 6⟩) .Pow (.constant .Number ⟨10, 11⟩) ⟨5, 11⟩) ⟨0, 11⟩) ⟨0, 11⟩])) 7) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "-x" [(.Minus, 0, 1), (.Name, 1, 2), (.Newline, 2, 2), (.EndOfFile, 2, 2)] with
    | some (.matched (.node (.module [.expr (.unaryOp .USub (.name .Load ⟨1, 2⟩) ⟨0, 2⟩) ⟨0, 2⟩])) 4) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "(a + b) * c" [(.Lpar, 0, 1), (.Name, 1, 2), (.Plus, 3, 4), (.Name, 5, 6), (.Rpar, 6, 7), (.Star, 8, 9), (.Name, 10, 11), (.Newline, 11, 11), (.EndOfFile, 11, 11)] with
    | some (.matched (.node (.module [.expr (.binOp (.binOp (.name .Load ⟨1, 2⟩) .Add (.name .Load ⟨5, 6⟩) ⟨1, 6⟩) .Mult (.name .Load ⟨10, 11⟩) ⟨0, 11⟩) ⟨0, 11⟩])) 9) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "not a and b or c" [(.KwNot, 0, 3), (.Name, 4, 5), (.KwAnd, 6, 9), (.Name, 10, 11), (.KwOr, 12, 14), (.Name, 15, 16), (.Newline, 16, 16), (.EndOfFile, 16, 16)] with
    | some (.matched (.node (.module [.expr (.boolOp .Or [.boolOp .And [.unaryOp .Not (.name .Load ⟨4, 5⟩) ⟨0, 5⟩, .name .Load ⟨10, 11⟩] ⟨0, 11⟩, .name .Load ⟨15, 16⟩] ⟨0, 16⟩) ⟨0, 16⟩])) 8) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "a if b else c" [(.Name, 0, 1), (.KwIf, 2, 4), (.Name, 5, 6), (.KwElse, 7, 11), (.Name, 12, 13), (.Newline, 13, 13), (.EndOfFile, 13, 13)] with
    | some (.matched (.node (.module [.expr (.ifExp (.name .Load ⟨5, 6⟩) (.name .Load ⟨0, 1⟩) (.name .Load ⟨12, 13⟩) ⟨0, 13⟩) ⟨0, 13⟩])) 7) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "(y := 1)" [(.Lpar, 0, 1), (.Name, 1, 2), (.ColonEqual, 3, 5), (.Number, 6, 7), (.Rpar, 7, 8), (.Newline, 8, 8), (.EndOfFile, 8, 8)] with
    | some (.matched (.node (.module [.expr (.namedExpr (.name .Store ⟨1, 2⟩) (.constant .Number ⟨6, 7⟩) ⟨1, 7⟩) ⟨0, 8⟩])) 7) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "a.b" [(.Name, 0, 1), (.Dot, 1, 2), (.Name, 2, 3), (.Newline, 3, 3), (.EndOfFile, 3, 3)] with
    | some (.matched (.node (.module [.expr (.attribute (.name .Load ⟨0, 1⟩) ⟨2, 3⟩ .Load ⟨0, 3⟩) ⟨0, 3⟩])) 5) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "f()" [(.Name, 0, 1), (.Lpar, 1, 2), (.Rpar, 2, 3), (.Newline, 3, 3), (.EndOfFile, 3, 3)] with
    | some (.matched (.node (.module [.expr (.call (.name .Load ⟨0, 1⟩) [] [] ⟨0, 3⟩) ⟨0, 3⟩])) 5) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "1 +" [(.Number, 0, 1), (.Plus, 2, 3), (.Newline, 3, 3), (.EndOfFile, 3, 3)] with
    | some .noMatch => true
    | _ => false) = true := by
  decide +kernel

example : (match check "x" [(.Name, 0, 1), (.Newline, 1, 1)] with
    | some .noMatch => true
    | _ => false) = true := by
  decide +kernel

end Spec.Examples
