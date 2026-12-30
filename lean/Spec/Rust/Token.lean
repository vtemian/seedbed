import Spec.Rust.Line

namespace Spec.Rust

inductive TokenKind where
  | bom | shebang | whitespace
  | line (style : CommentStyle)
  | block (style : CommentStyle)
  | word
  | openParen | closeParen | openBracket | closeBracket | openBrace | closeBrace
  | eof
  deriving DecidableEq, Repr

structure Token where
  kind : TokenKind
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

inductive LexIssue where
  | bareCr
  | unterminated (style : CommentStyle)
  | invalidUtf8
  | unsupported
  | sourceTooLong
  | tokenLimit
  deriving DecidableEq, Repr

structure LexError where
  issue : LexIssue
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

def packToken (kind : TokenKind) (stop : Nat) : Option (TokenKind × Nat) :=
  if stop ≤ 0xFFFF_FFFF then some (kind, stop) else none

def expandTokens : Nat → List (TokenKind × Nat) → List Token
  | _, [] => []
  | start, (kind, stop) :: rest => ⟨kind, start, stop⟩ :: expandTokens stop rest

def tokenSpan (entries : List (TokenKind × Nat)) (index : Nat) : Option (Nat × Nat) := do
  let token ← (expandTokens 0 entries)[index]?
  if token.start ≤ token.stop then some (token.start, token.stop) else none

example : packToken .eof 4294967295 = some (.eof, 4294967295) := by decide

example : packToken .eof 4294967296 = none := by decide

example : expandTokens 0 [(.bom, 3), (.word, 5), (.eof, 5)] =
    [⟨.bom, 0, 3⟩, ⟨.word, 3, 5⟩, ⟨.eof, 5, 5⟩] := by rfl

example : tokenSpan [(.whitespace, 2), (.word, 1)] 1 = none := by decide

end Spec.Rust
