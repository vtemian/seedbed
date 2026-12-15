import Spec.Actions

namespace Spec.Examples

open Spec

def lex (ts : List (TokenKind × Nat × Nat)) : List Tok :=
  ts.map fun (k, s, e) => ⟨k, s, e⟩

def check (src : String) (ts : List (TokenKind × Nat × Nat)) : Option (Outcome Value) :=
  parseFile (noMatchStubs) (Body.word src) (lex ts) 1000

def testBody : Rule → Peg Rule
  | .slices => .choice [.seq [.ref .expression]]
  | _ => Peg.never

def testAction (_src : List Nat) (_toks : List Tok) (r : Rule) (_p _q : Nat) (t : PTree Value) : Value :=
  match r, t with
  | .slices, .alt 0 (.seq [.val v]) => v
  | _, _ => .none

def testStubs : Stubs where
  body := testBody
  leftRec _ := false
  leader _ := none
  action := testAction
  advancing r _ _ := by cases r <;> decide +kernel

def checkStubs (src : String) (ts : List (TokenKind × Nat × Nat)) : Option (Outcome Value) :=
  parseFile testStubs (Body.word src) (lex ts) 1000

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

example : (match check "a," [(.Name, 0, 1), (.Comma, 1, 2), (.Newline, 2, 2), (.EndOfFile, 2, 2)] with
    | some (.matched (.node (.module [.expr (.tuple [.name .Load ⟨0, 1⟩] .Load ⟨0, 2⟩) ⟨0, 2⟩])) 4) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "a, b," [(.Name, 0, 1), (.Comma, 1, 2), (.Name, 3, 4), (.Comma, 4, 5), (.Newline, 5, 5), (.EndOfFile, 5, 5)] with
    | some (.matched (.node (.module [.expr (.tuple [.name .Load ⟨0, 1⟩, .name .Load ⟨3, 4⟩] .Load ⟨0, 5⟩) ⟨0, 5⟩])) 6) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "*a, b" [(.Star, 0, 1), (.Name, 1, 2), (.Comma, 2, 3), (.Name, 4, 5), (.Newline, 5, 5), (.EndOfFile, 5, 5)] with
    | some (.matched (.node (.module [.expr (.tuple [.starred (.name .Load ⟨1, 2⟩) .Load ⟨0, 2⟩, .name .Load ⟨4, 5⟩] .Load ⟨0, 5⟩) ⟨0, 5⟩])) 6) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "a; b;" [(.Name, 0, 1), (.Semi, 1, 2), (.Name, 3, 4), (.Semi, 4, 5), (.Newline, 5, 5), (.EndOfFile, 5, 5)] with
    | some (.matched (.node (.module [.expr (.name .Load ⟨0, 1⟩) ⟨0, 1⟩, .expr (.name .Load ⟨3, 4⟩) ⟨3, 4⟩])) 6) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "raise X from Y" [(.KwRaise, 0, 5), (.Name, 6, 7), (.KwFrom, 8, 12), (.Name, 13, 14), (.Newline, 14, 14), (.EndOfFile, 14, 14)] with
    | some (.matched (.node (.module [.raise (some (.name .Load ⟨6, 7⟩)) (some (.name .Load ⟨13, 14⟩)) ⟨0, 14⟩])) 6) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "lambda: x" [(.KwLambda, 0, 6), (.Colon, 6, 7), (.Name, 8, 9), (.Newline, 9, 9), (.EndOfFile, 9, 9)] with
    | some (.matched (.node (.module [.expr (.lambda (.arguments [] [] none [] [] none [] ⟨6, 6⟩)
        (.name .Load ⟨8, 9⟩) ⟨0, 9⟩) ⟨0, 9⟩])) 5) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "lambda x: x" [(.KwLambda, 0, 6), (.Name, 7, 8), (.Colon, 8, 9), (.Name, 10, 11), (.Newline, 11, 11), (.EndOfFile, 11, 11)] with
    | some (.matched (.node (.module [.expr (.lambda (.arguments [] [.arg none ⟨7, 8⟩] none [] [] none [] ⟨7, 8⟩)
        (.name .Load ⟨10, 11⟩) ⟨0, 11⟩) ⟨0, 11⟩])) 6) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "True" [(.KwTrue, 0, 4), (.Newline, 4, 4), (.EndOfFile, 4, 4)] with
    | some (.matched (.node (.module [.expr (.constant .True ⟨0, 4⟩) ⟨0, 4⟩])) 3) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "False" [(.KwFalse, 0, 5), (.Newline, 5, 5), (.EndOfFile, 5, 5)] with
    | some (.matched (.node (.module [.expr (.constant .False ⟨0, 5⟩) ⟨0, 5⟩])) 3) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "None" [(.KwNone, 0, 4), (.Newline, 4, 4), (.EndOfFile, 4, 4)] with
    | some (.matched (.node (.module [.expr (.constant .None ⟨0, 4⟩) ⟨0, 4⟩])) 3) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "..." [(.Ellipsis, 0, 3), (.Newline, 3, 3), (.EndOfFile, 3, 3)] with
    | some (.matched (.node (.module [.expr (.constant .Ellipsis ⟨0, 3⟩) ⟨0, 3⟩])) 3) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "await x" [(.KwAwait, 0, 5), (.Name, 6, 7), (.Newline, 7, 7), (.EndOfFile, 7, 7)] with
    | some (.matched (.node (.module [.expr (.await (.name .Load ⟨6, 7⟩) ⟨0, 7⟩) ⟨0, 7⟩])) 4) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "~x" [(.Tilde, 0, 1), (.Name, 1, 2), (.Newline, 2, 2), (.EndOfFile, 2, 2)] with
    | some (.matched (.node (.module [.expr (.unaryOp .Invert (.name .Load ⟨1, 2⟩) ⟨0, 2⟩) ⟨0, 2⟩])) 4) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "+x" [(.Plus, 0, 1), (.Name, 1, 2), (.Newline, 2, 2), (.EndOfFile, 2, 2)] with
    | some (.matched (.node (.module [.expr (.unaryOp .UAdd (.name .Load ⟨1, 2⟩) ⟨0, 2⟩) ⟨0, 2⟩])) 4) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "a << b >> c" [(.Name, 0, 1), (.LeftShift, 2, 4), (.Name, 5, 6), (.RightShift, 7, 9), (.Name, 10, 11), (.Newline, 11, 11), (.EndOfFile, 11, 11)] with
    | some (.matched (.node (.module [.expr (.binOp (.binOp (.name .Load ⟨0, 1⟩) .LShift (.name .Load ⟨5, 6⟩) ⟨0, 6⟩) .RShift (.name .Load ⟨10, 11⟩) ⟨0, 11⟩) ⟨0, 11⟩])) 7) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "a @ b // c % d" [(.Name, 0, 1), (.At, 2, 3), (.Name, 4, 5), (.DoubleSlash, 6, 8), (.Name, 9, 10), (.Percent, 11, 12), (.Name, 13, 14), (.Newline, 14, 14), (.EndOfFile, 14, 14)] with
    | some (.matched (.node (.module [.expr (.binOp (.binOp (.binOp (.name .Load ⟨0, 1⟩) .MatMult (.name .Load ⟨4, 5⟩) ⟨0, 5⟩) .FloorDiv (.name .Load ⟨9, 10⟩) ⟨0, 10⟩) .Mod (.name .Load ⟨13, 14⟩) ⟨0, 14⟩) ⟨0, 14⟩])) 9) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "type" [(.Name, 0, 4), (.Newline, 4, 4), (.EndOfFile, 4, 4)] with
    | some (.matched (.node (.module [.expr (.name .Load ⟨0, 4⟩) ⟨0, 4⟩])) 3) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "type.x" [(.Name, 0, 4), (.Dot, 4, 5), (.Name, 5, 6), (.Newline, 6, 6), (.EndOfFile, 6, 6)] with
    | some (.matched (.node (.module [.expr (.attribute (.name .Load ⟨0, 4⟩) ⟨5, 6⟩ .Load ⟨0, 6⟩) ⟨0, 6⟩])) 5) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "(y)" [(.Lpar, 0, 1), (.Name, 1, 2), (.Rpar, 2, 3), (.Newline, 3, 3), (.EndOfFile, 3, 3)] with
    | some (.matched (.node (.module [.expr (.name .Load ⟨1, 2⟩) ⟨0, 3⟩])) 5) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "(a := 1 := 2)" [(.Lpar, 0, 1), (.Name, 1, 2), (.ColonEqual, 3, 5),
    (.Number, 6, 7), (.ColonEqual, 8, 10), (.Number, 11, 12), (.Rpar, 12, 13), (.Newline, 13, 13),
    (.EndOfFile, 13, 13)] with
    | some .noMatch => true
    | _ => false) = true := by
  decide +kernel

example : (match check "f(x)" [(.Name, 0, 1), (.Lpar, 1, 2), (.Name, 2, 3), (.Rpar, 3, 4),
      (.Newline, 4, 4), (.EndOfFile, 4, 4)] with
    | some (.matched (.node (.module [.expr (.call (.name .Load ⟨0, 1⟩) [.name .Load ⟨2, 3⟩] [] ⟨0, 4⟩) ⟨0, 4⟩])) 6) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "f(a, *b, c=d, **e,)" [(.Name, 0, 1), (.Lpar, 1, 2), (.Name, 2, 3), (.Comma, 3, 4),
      (.Star, 5, 6), (.Name, 6, 7), (.Comma, 7, 8), (.Name, 9, 10), (.Equal, 10, 11), (.Name, 11, 12),
      (.Comma, 12, 13), (.DoubleStar, 14, 16), (.Name, 16, 17), (.Comma, 17, 18), (.Rpar, 18, 19),
      (.Newline, 19, 19), (.EndOfFile, 19, 19)] with
    | some (.matched (.node (.module [.expr (.call (.name .Load ⟨0, 1⟩)
        [.name .Load ⟨2, 3⟩, .starred (.name .Load ⟨6, 7⟩) .Load ⟨5, 7⟩]
        [.keyword (some ⟨9, 10⟩) (.name .Load ⟨11, 12⟩) ⟨9, 12⟩,
         .keyword none (.name .Load ⟨16, 17⟩) ⟨14, 17⟩] ⟨0, 19⟩) ⟨0, 19⟩])) 17) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "f(a=b, *c)" [(.Name, 0, 1), (.Lpar, 1, 2), (.Name, 2, 3), (.Equal, 3, 4),
      (.Name, 4, 5), (.Comma, 5, 6), (.Star, 7, 8), (.Name, 8, 9), (.Rpar, 9, 10),
      (.Newline, 10, 10), (.EndOfFile, 10, 10)] with
    | some (.matched (.node (.module [.expr (.call (.name .Load ⟨0, 1⟩)
        [.starred (.name .Load ⟨8, 9⟩) .Load ⟨7, 9⟩]
        [.keyword (some ⟨2, 3⟩) (.name .Load ⟨4, 5⟩) ⟨2, 5⟩] ⟨0, 10⟩) ⟨0, 10⟩])) 11) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "f(a=b, c)" [(.Name, 0, 1), (.Lpar, 1, 2), (.Name, 2, 3), (.Equal, 3, 4),
      (.Name, 4, 5), (.Comma, 5, 6), (.Name, 7, 8), (.Rpar, 8, 9), (.Newline, 9, 9),
      (.EndOfFile, 9, 9)] with
    | some .noMatch => true
    | _ => false) = true := by
  decide +kernel

example : (match check "f(**a, *b)" [(.Name, 0, 1), (.Lpar, 1, 2), (.DoubleStar, 2, 4), (.Name, 4, 5),
      (.Comma, 5, 6), (.Star, 7, 8), (.Name, 8, 9), (.Rpar, 9, 10), (.Newline, 10, 10),
      (.EndOfFile, 10, 10)] with
    | some .noMatch => true
    | _ => false) = true := by
  decide +kernel

example : (match check "f(a := 1)" [(.Name, 0, 1), (.Lpar, 1, 2), (.Name, 2, 3), (.ColonEqual, 4, 6),
      (.Number, 7, 8), (.Rpar, 8, 9), (.Newline, 9, 9), (.EndOfFile, 9, 9)] with
    | some (.matched (.node (.module [.expr (.call (.name .Load ⟨0, 1⟩)
        [.namedExpr (.name .Store ⟨2, 3⟩) (.constant .Number ⟨7, 8⟩) ⟨2, 8⟩] [] ⟨0, 9⟩) ⟨0, 9⟩])) 8) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "a[*b]" [(.Name, 0, 1), (.Lsqb, 1, 2), (.Star, 2, 3), (.Name, 3, 4),
      (.Rsqb, 4, 5), (.Newline, 5, 5), (.EndOfFile, 5, 5)] with
    | some (.matched (.node (.module [.expr (.subscript (.name .Load ⟨0, 1⟩)
        (.tuple [.starred (.name .Load ⟨3, 4⟩) .Load ⟨2, 4⟩] .Load ⟨2, 4⟩) .Load ⟨0, 5⟩) ⟨0, 5⟩])) 7) => true
    | _ => false) = true := by
  decide +kernel

def cutToks : List Tok := [⟨.Name, 0, 1⟩, ⟨.EndOfFile, 1, 1⟩]

def noRules : Nat → Rule → Option (Res Value) := fun _ _ => none

example : (match exec [120] cutToks noRules []
    (.choice [.seq [.seq [.tok .Name, .cut, .tok .Plus], .tok .Minus], .seq [.tok .Name]]) 0 with
    | some (.ok (.alt 1 (.seq [.tok 0])) 1) => true
    | _ => false) = true := by
  decide +kernel

example : (match exec [120] cutToks noRules []
    (.choice [.seq [.tok .Name, .cut, .tok .Plus], .seq [.tok .Name]]) 0 with
    | some .fail => true
    | _ => false) = true := by
  decide +kernel

example : (match check "a | b & c" [(.Name, 0, 1), (.Vbar, 2, 3), (.Name, 4, 5), (.Amper, 6, 7), (.Name, 8, 9), (.Newline, 9, 9), (.EndOfFile, 9, 9)] with
    | some (.matched (.node (.module [.expr (.binOp (.name .Load ⟨0, 1⟩) .BitOr (.binOp (.name .Load ⟨4, 5⟩) .BitAnd (.name .Load ⟨8, 9⟩) ⟨4, 9⟩) ⟨0, 9⟩) ⟨0, 9⟩])) 7) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "a ^ b" [(.Name, 0, 1), (.Circumflex, 2, 3), (.Name, 4, 5), (.Newline, 5, 5), (.EndOfFile, 5, 5)] with
    | some (.matched (.node (.module [.expr (.binOp (.name .Load ⟨0, 1⟩) .BitXor (.name .Load ⟨4, 5⟩) ⟨0, 5⟩) ⟨0, 5⟩])) 5) => true
    | _ => false) = true := by
  decide +kernel

example : (match checkStubs "a < b" [(.Name, 0, 1), (.Less, 2, 3), (.Name, 4, 5), (.Newline, 5, 5), (.EndOfFile, 5, 5)] with
    | some (.matched (.node (.module [.expr (.compare (.name .Load ⟨0, 1⟩) [.Lt] [.name .Load ⟨4, 5⟩] ⟨0, 5⟩) ⟨0, 5⟩])) 5) => true
    | _ => false) = true := by
  decide +kernel

example : (match checkStubs "a[b]" [(.Name, 0, 1), (.Lsqb, 1, 2), (.Name, 2, 3), (.Rsqb, 3, 4), (.Newline, 4, 4), (.EndOfFile, 4, 4)] with
    | some (.matched (.node (.module [.expr (.subscript (.name .Load ⟨0, 1⟩) (.name .Load ⟨2, 3⟩) .Load ⟨0, 4⟩) ⟨0, 4⟩])) 6) => true
    | _ => false) = true := by
  decide +kernel

example : (match checkStubs "f(x)" [(.Name, 0, 1), (.Lpar, 1, 2), (.Name, 2, 3), (.Rpar, 3, 4), (.Newline, 4, 4), (.EndOfFile, 4, 4)] with
    | some (.matched (.node (.module [.expr (.call (.name .Load ⟨0, 1⟩) [.name .Load ⟨2, 3⟩] [] ⟨0, 4⟩) ⟨0, 4⟩])) 6) => true
    | _ => false) = true := by
  decide +kernel

example : (match checkStubs "f(x for y in z)" [(.Name, 0, 1), (.Lpar, 1, 2), (.Name, 2, 3), (.KwFor, 4, 7), (.Name, 8, 9), (.KwIn, 10, 12), (.Name, 13, 14), (.Rpar, 14, 15), (.Newline, 15, 15), (.EndOfFile, 15, 15)] with
    | some (.matched (.node (.module [.expr (.call (.name .Load ⟨0, 1⟩) [.ext "GeneratorExp" [.name .Load ⟨2, 3⟩, .comprehension (.name .Store ⟨8, 9⟩) (.name .Load ⟨13, 14⟩) [] 0 ⟨4, 14⟩] ⟨1, 15⟩] [] ⟨0, 15⟩) ⟨0, 15⟩])) 10) => true
    | _ => false) = true := by
  decide +kernel

example : (match checkStubs "[x async for y in z if w]" [(.Lsqb, 0, 1), (.Name, 1, 2), (.KwAsync, 3, 8), (.KwFor, 9, 12), (.Name, 13, 14), (.KwIn, 15, 17), (.Name, 18, 19), (.KwIf, 20, 22), (.Name, 23, 24), (.Rsqb, 24, 25), (.Newline, 25, 25), (.EndOfFile, 25, 25)] with
    | some (.matched (.node (.module [.expr (.ext "ListComp" [.name .Load ⟨1, 2⟩, .comprehension (.name .Store ⟨13, 14⟩) (.name .Load ⟨18, 19⟩) [.name .Load ⟨23, 24⟩] 1 ⟨3, 24⟩] ⟨0, 25⟩) ⟨0, 25⟩])) 12) => true
    | _ => false) = true := by
  decide +kernel

example : (match checkStubs "if x: pass" [(.KwIf, 0, 2), (.Name, 3, 4), (.Colon, 4, 5), (.KwPass, 6, 10), (.Newline, 10, 10), (.EndOfFile, 10, 10)] with
    | some (.matched (.node (.module [.ifStmt (.name .Load ⟨3, 4⟩) [.pass ⟨6, 10⟩] [] ⟨0, 10⟩])) 6) => true
    | _ => false) = true := by
  decide +kernel

example : (match checkStubs "if x:\n pass\nelse: pass" [(.KwIf, 0, 2), (.Name, 3, 4), (.Colon, 4, 5), (.Newline, 5, 6), (.Indent, 6, 7), (.KwPass, 7, 11), (.Newline, 11, 12), (.Dedent, 12, 12), (.KwElse, 12, 16), (.Colon, 16, 17), (.KwPass, 18, 22), (.Newline, 22, 23), (.EndOfFile, 23, 23)] with
    | some (.matched (.node (.module [.ifStmt (.name .Load ⟨3, 4⟩) [.pass ⟨7, 11⟩] [.pass ⟨18, 22⟩] ⟨0, 22⟩])) 13) => true
    | _ => false) = true := by
  decide +kernel

example : (match checkStubs "while x:\n pass\n" [(.KwWhile, 0, 5), (.Name, 6, 7), (.Colon, 7, 8), (.Newline, 8, 9), (.Indent, 9, 10), (.KwPass, 10, 14), (.Newline, 14, 15), (.Dedent, 15, 15), (.EndOfFile, 15, 15)] with
    | some (.matched (.node (.module [.whileStmt (.name .Load ⟨6, 7⟩) [.pass ⟨10, 14⟩] [] ⟨0, 14⟩])) 9) => true
    | _ => false) = true := by
  decide +kernel

example : (match checkStubs "if x:\n pass\nelse pass" [(.KwIf, 0, 2), (.Name, 3, 4), (.Colon, 4, 5), (.Newline, 5, 6), (.Indent, 6, 7), (.KwPass, 7, 11), (.Newline, 11, 12), (.Dedent, 12, 12), (.KwElse, 12, 16), (.KwPass, 17, 21), (.Newline, 21, 22), (.EndOfFile, 22, 22)] with
    | some .error => true
    | _ => false) = true := by
  decide +kernel

example : (match checkStubs "(yield)" [(.Lpar, 0, 1), (.KwYield, 1, 6), (.Rpar, 6, 7), (.Newline, 7, 7), (.EndOfFile, 7, 7)] with
    | some (.matched (.node (.module [.expr (.ext "Yield" [] ⟨1, 6⟩) ⟨0, 7⟩])) 5) => true
    | _ => false) = true := by
  decide +kernel

def flatPasses : List (TokenKind × Nat × Nat) :=
  [(.KwPass, 0, 4), (.Newline, 4, 5), (.KwPass, 5, 9), (.Newline, 9, 10), (.KwPass, 10, 14), (.Newline, 14, 15),
    (.KwPass, 15, 19), (.Newline, 19, 20), (.KwPass, 20, 24), (.Newline, 24, 25), (.KwPass, 25, 29), (.Newline, 29, 30),
    (.KwPass, 30, 34), (.Newline, 34, 35), (.KwPass, 35, 39), (.Newline, 39, 40), (.KwPass, 40, 44), (.Newline, 44, 45),
    (.KwPass, 45, 49), (.Newline, 49, 50), (.KwPass, 50, 54), (.Newline, 54, 55), (.KwPass, 55, 59), (.Newline, 59, 60),
    (.KwPass, 60, 64), (.Newline, 64, 65), (.KwPass, 65, 69), (.Newline, 69, 70), (.KwPass, 70, 74), (.Newline, 74, 75),
    (.KwPass, 75, 79), (.Newline, 79, 80), (.KwPass, 80, 84), (.Newline, 84, 85), (.KwPass, 85, 89), (.Newline, 89, 90),
    (.KwPass, 90, 94), (.Newline, 94, 95), (.KwPass, 95, 99), (.Newline, 99, 100), (.KwPass, 100, 104), (.Newline, 104, 105),
    (.KwPass, 105, 109), (.Newline, 109, 110), (.KwPass, 110, 114), (.Newline, 114, 115), (.KwPass, 115, 119), (.Newline, 119, 120),
    (.KwPass, 120, 124), (.Newline, 124, 125), (.KwPass, 125, 129), (.Newline, 129, 130), (.KwPass, 130, 134), (.Newline, 134, 135),
    (.KwPass, 135, 139), (.Newline, 139, 140), (.KwPass, 140, 144), (.Newline, 144, 145), (.KwPass, 145, 149), (.Newline, 149, 150),
    (.KwPass, 150, 154), (.Newline, 154, 155), (.KwPass, 155, 159), (.Newline, 159, 160), (.KwPass, 160, 164), (.Newline, 164, 165),
    (.KwPass, 165, 169), (.Newline, 169, 170), (.KwPass, 170, 174), (.Newline, 174, 175), (.KwPass, 175, 179), (.Newline, 179, 180),
    (.KwPass, 180, 184), (.Newline, 184, 185), (.KwPass, 185, 189), (.Newline, 189, 190), (.KwPass, 190, 194), (.Newline, 194, 195),
    (.KwPass, 195, 199), (.Newline, 199, 200), (.KwPass, 200, 204), (.Newline, 204, 205), (.KwPass, 205, 209), (.Newline, 209, 210),
    (.KwPass, 210, 214), (.Newline, 214, 215), (.KwPass, 215, 219), (.Newline, 219, 220), (.KwPass, 220, 224), (.Newline, 224, 225),
    (.KwPass, 225, 229), (.Newline, 229, 230), (.KwPass, 230, 234), (.Newline, 234, 235), (.KwPass, 235, 239), (.Newline, 239, 240),
    (.KwPass, 240, 244), (.Newline, 244, 245), (.KwPass, 245, 249), (.Newline, 249, 250),
    (.EndOfFile, 250, 250)]

example : (match parseFile noMatchStubs (Body.word (String.join (List.replicate 50 "pass\n")))
    (lex flatPasses) 40 with
    | some (.matched _ 101) => true
    | _ => false) = true := by
  decide +kernel

def flatSum : List (TokenKind × Nat × Nat) :=
  [(.Name, 0, 1), (.Plus, 2, 3), (.Name, 4, 5), (.Plus, 6, 7), (.Name, 8, 9), (.Plus, 10, 11),
    (.Name, 12, 13), (.Plus, 14, 15), (.Name, 16, 17), (.Plus, 18, 19), (.Name, 20, 21), (.Plus, 22, 23),
    (.Name, 24, 25), (.Plus, 26, 27), (.Name, 28, 29), (.Plus, 30, 31), (.Name, 32, 33), (.Plus, 34, 35),
    (.Name, 36, 37), (.Plus, 38, 39), (.Name, 40, 41), (.Plus, 42, 43), (.Name, 44, 45), (.Plus, 46, 47),
    (.Name, 48, 49), (.Plus, 50, 51), (.Name, 52, 53), (.Plus, 54, 55), (.Name, 56, 57), (.Plus, 58, 59),
    (.Name, 60, 61), (.Plus, 62, 63), (.Name, 64, 65), (.Plus, 66, 67), (.Name, 68, 69), (.Plus, 70, 71),
    (.Name, 72, 73), (.Plus, 74, 75), (.Name, 76, 77), (.Plus, 78, 79), (.Name, 80, 81), (.Plus, 82, 83),
    (.Name, 84, 85), (.Plus, 86, 87), (.Name, 88, 89), (.Plus, 90, 91), (.Name, 92, 93), (.Plus, 94, 95),
    (.Name, 96, 97), (.Plus, 98, 99), (.Name, 100, 101), (.Plus, 102, 103), (.Name, 104, 105), (.Plus, 106, 107),
    (.Name, 108, 109), (.Plus, 110, 111), (.Name, 112, 113), (.Plus, 114, 115), (.Name, 116, 117),
    (.Newline, 117, 117), (.EndOfFile, 117, 117)]

example : (match parseFile noMatchStubs (Body.word (" + ".intercalate (List.replicate 30 "a")))
    (lex flatSum) 40 with
    | some (.matched _ 61) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "for x in y: pass" [(.KwFor, 0, 3), (.Name, 4, 5), (.KwIn, 6, 8), (.Name, 9, 10), (.Colon, 10, 11), (.KwPass, 12, 16), (.Newline, 16, 16), (.EndOfFile, 16, 16)] with
    | some (.matched (.node (.module [.forStmt (.name .Store ⟨4, 5⟩) (.name .Load ⟨9, 10⟩) [.pass ⟨12, 16⟩] [] ⟨0, 16⟩])) 8) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "async for x in y: pass" [(.KwAsync, 0, 5), (.KwFor, 6, 9), (.Name, 10, 11), (.KwIn, 12, 14), (.Name, 15, 16), (.Colon, 16, 17), (.KwPass, 18, 22), (.Newline, 22, 22), (.EndOfFile, 22, 22)] with
    | some (.matched (.node (.module [.asyncForStmt (.name .Store ⟨10, 11⟩) (.name .Load ⟨15, 16⟩) [.pass ⟨18, 22⟩] [] ⟨0, 22⟩])) 9) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "with a as b: pass" [(.KwWith, 0, 4), (.Name, 5, 6), (.KwAs, 7, 9), (.Name, 10, 11), (.Colon, 11, 12), (.KwPass, 13, 17), (.Newline, 17, 17), (.EndOfFile, 17, 17)] with
    | some (.matched (.node (.module [.withStmt [.withItem (.name .Load ⟨5, 6⟩) (some (.name .Store ⟨10, 11⟩)) ⟨5, 11⟩] [.pass ⟨13, 17⟩] ⟨0, 17⟩])) 8) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "try: pass\nexcept E as e: pass" [(.KwTry, 0, 3), (.Colon, 3, 4), (.KwPass, 5, 9), (.Newline, 9, 10), (.KwExcept, 10, 16), (.Name, 17, 18), (.KwAs, 19, 21), (.Name, 22, 23), (.Colon, 23, 24), (.KwPass, 25, 29), (.Newline, 29, 29), (.EndOfFile, 29, 29)] with
    | some (.matched (.node (.module [.tryStmt [.pass ⟨5, 9⟩] [.exceptHandler (some (.name .Load ⟨17, 18⟩)) (some ⟨22, 23⟩) [.pass ⟨25, 29⟩] ⟨10, 29⟩] [] [] ⟨0, 29⟩])) 12) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "try: pass\nexcept* E: pass" [(.KwTry, 0, 3), (.Colon, 3, 4), (.KwPass, 5, 9), (.Newline, 9, 10), (.KwExcept, 10, 16), (.Star, 16, 17), (.Name, 18, 19), (.Colon, 19, 20), (.KwPass, 21, 25), (.Newline, 25, 25), (.EndOfFile, 25, 25)] with
    | some (.matched (.node (.module [.tryStarStmt [.pass ⟨5, 9⟩] [.exceptHandler (some (.name .Load ⟨18, 19⟩)) none [.pass ⟨21, 25⟩] ⟨10, 25⟩] [] [] ⟨0, 25⟩])) 11) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "try: pass\nexcept: pass\nelse: pass\nfinally: pass" [(.KwTry, 0, 3), (.Colon, 3, 4), (.KwPass, 5, 9), (.Newline, 9, 10), (.KwExcept, 10, 16), (.Colon, 16, 17), (.KwPass, 18, 22), (.Newline, 22, 23), (.KwElse, 23, 27), (.Colon, 27, 28), (.KwPass, 29, 33), (.Newline, 33, 34), (.KwFinally, 34, 41), (.Colon, 41, 42), (.KwPass, 43, 47), (.Newline, 47, 47), (.EndOfFile, 47, 47)] with
    | some (.matched (.node (.module [.tryStmt [.pass ⟨5, 9⟩] [.exceptHandler none none [.pass ⟨18, 22⟩] ⟨10, 22⟩] [.pass ⟨29, 33⟩] [.pass ⟨43, 47⟩] ⟨0, 47⟩])) 17) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "for x in y pass" [(.KwFor, 0, 3), (.Name, 4, 5), (.KwIn, 6, 8), (.Name, 9, 10), (.KwPass, 11, 15), (.Newline, 15, 15), (.EndOfFile, 15, 15)] with
    | some .noMatch => true
    | _ => false) = true := by
  decide +kernel

example : (match check "match x:\n case 1: pass\n" [(.Name, 0, 5), (.Name, 6, 7), (.Colon, 7, 8), (.Newline, 8, 9), (.Indent, 9, 10), (.Name, 10, 14), (.Number, 15, 16), (.Colon, 16, 17), (.KwPass, 18, 22), (.Newline, 22, 23), (.Dedent, 23, 23), (.EndOfFile, 23, 23)] with
    | some (.matched (.node (.module [.matchStmt (.name .Load ⟨6, 7⟩) [.matchCase (.matchValue (.constant .Number ⟨15, 16⟩) ⟨15, 16⟩) none [.pass ⟨18, 22⟩] ⟨10, 22⟩] ⟨0, 22⟩])) 12) => true
    | _ => false) = true := by
  decide +kernel

example : (match check "match x:\n case 1: pass\n" [(.Name, 0, 5), (.Name, 6, 7), (.Colon, 7, 8), (.Newline, 8, 9), (.Indent, 9, 10), (.Dedent, 23, 23), (.EndOfFile, 23, 23)] with
    | some .noMatch => true
    | _ => false) = true := by
  decide +kernel

def dotted : List Tok := lex [(.Name, 0, 1), (.Dot, 1, 2), (.Name, 2, 3), (.Dot, 3, 4), (.Name, 4, 5),
  (.Lpar, 5, 6), (.EndOfFile, 6, 6)]

example : (match parseRule (grammar pegenStubs) (Body.word "a.b.c(") dotted 6 .name_or_attr 0 with
    | some (.matched _ 5) => true
    | _ => false) = true := by
  decide +kernel

example : (match parseRule (grammar pegenStubs) (Body.word "a.b.c(") dotted 6 .attr 0 with
    | some (.matched _ 5) => true
    | _ => false) = true := by
  decide +kernel

example : (match parseRule (grammar pegenStubs) (Body.word "a.b.c(") dotted 6 .attr 4 with
    | some .noMatch => true
    | _ => false) = true := by
  decide +kernel

example : (match parseRule (grammar pegenStubs) (Body.word "a.b.c(") dotted 6 .name_or_attr 4 with
    | some (.matched _ 5) => true
    | _ => false) = true := by
  decide +kernel

end Spec.Examples
