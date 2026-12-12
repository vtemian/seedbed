import Spec.Lexical.Basic

namespace Spec.Lexical

def assignment_operator : List (String × TokenKind) :=
  [ ("+=", .PlusEqual), ("-=", .MinEqual), ("*=", .StarEqual), ("**=", .DoubleStarEqual)
  , ("/=", .SlashEqual), ("//=", .DoubleSlashEqual), ("%=", .PercentEqual), ("&=", .AmperEqual)
  , ("|=", .VbarEqual), ("^=", .CircumflexEqual), ("<<=", .LeftShiftEqual)
  , (">>=", .RightShiftEqual), ("@=", .AtEqual), (":=", .ColonEqual) ]

def bitwise_operator : List (String × TokenKind) :=
  [ ("&", .Amper), ("|", .Vbar), ("^", .Circumflex), ("~", .Tilde), ("<<", .LeftShift)
  , (">>", .RightShift) ]

def comparison_operator : List (String × TokenKind) :=
  [ ("<=", .LessEqual), (">=", .GreaterEqual), ("<", .Less), (">", .Greater), ("==", .EqEqual)
  , ("!=", .NotEqual) ]

def enclosing_delimiter : List (String × TokenKind) :=
  [("(", .Lpar), (")", .Rpar), ("[", .Lsqb), ("]", .Rsqb), ("{", .Lbrace), ("}", .Rbrace)]

def other_delimiter : List (String × TokenKind) :=
  [(",", .Comma), (":", .Colon), ("!", .Exclamation), (";", .Semi), ("=", .Equal), ("->", .Rarrow)]

def arithmetic_operator : List (String × TokenKind) :=
  [ ("+", .Plus), ("-", .Minus), ("**", .DoubleStar), ("*", .Star), ("//", .DoubleSlash)
  , ("/", .Slash), ("%", .Percent) ]

def other_op : List (String × TokenKind) := [(".", .Dot), ("@", .At)]

def OP : List (String × TokenKind) :=
  assignment_operator ++ bitwise_operator ++ comparison_operator ++ enclosing_delimiter ++
  other_delimiter ++ arithmetic_operator ++ [("...", .Ellipsis)] ++ other_op

def OP_outside_fields : List (String × TokenKind) := OP.filter fun op => op.1 != "!"

def longest_symbol (table : List (String × TokenKind)) (w : List Nat) : Option (String × TokenKind) :=
  (table.filter fun op => (ascii op.1).isPrefixOf w).foldl
    (fun best op => if best.all fun b => b.1.length < op.1.length then some op else best) none

def operators (s : List Nat) (i : Nat) : Except LexError Tok :=
  match longest_symbol OP_outside_fields (s.drop i) with
  | some op => .ok ⟨op.2, i, i + op.1.length⟩
  | none => .error (.UnexpectedByte i)

end Spec.Lexical
