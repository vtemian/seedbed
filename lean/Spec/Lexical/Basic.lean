import Spec.Peg

namespace Spec.Lexical

deriving instance DecidableEq for Tok

inductive LexError where
  | UnexpectedByte (offset : Nat)
  | NullByte (offset : Nat)
  | UnsupportedEncoding (offset : Nat)
  | InconsistentTabs (offset : Nat)
  | TooManyIndentLevels (offset : Nat)
  | IndentTooWide (offset : Nat)
  | InconsistentDedent (offset : Nat)
  | UnmatchedBracket (offset : Nat)
  | UnclosedBracket (offset : Nat)
  | TooManyNestedBrackets (offset : Nat)
  | TooManyNestedStrings (offset : Nat)
  | TooManyNestedFields (offset : Nat)
  deriving DecidableEq, Repr

def ascii (text : String) : List Nat := text.toList.map Char.toNat

def between (lo hi : Char) (c : Nat) : Bool := lo.toNat ≤ c && c ≤ hi.toNat

def is (ch : Char) (c : Nat) : Bool := c == ch.toNat

def oneOf (chars : String) (c : Nat) : Bool := chars.toList.any fun ch => is ch c

end Spec.Lexical
