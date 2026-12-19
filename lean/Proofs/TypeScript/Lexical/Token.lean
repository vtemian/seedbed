import Proofs.TypeScript.View
open Aeneas Aeneas.Std

namespace seedbed_typescript

open Spec.TypeScript

def specMode : token.Mode → Mode
  | .Ts => .ts
  | .Tsx => .tsx

def specGoal : token.Goal → Goal
  | .Normal => .normal
  | .Regex => .regex
  | .TypeDelimiter => .typeDelimiter
  | .JsxTag => .jsxTag

def specTokenKind : token.TokenKind → TokenKind
  | .Identifier => .identifier
  | .Integer => .integer
  | .Regex => .regex
  | .KwConst => .kwConst
  | .KwIf => .kwIf
  | .KwNumber => .kwNumber
  | .LeftParen => .leftParen
  | .RightParen => .rightParen
  | .LeftBrace => .leftBrace
  | .RightBrace => .rightBrace
  | .Less => .less
  | .Greater => .greater
  | .Comma => .comma
  | .Colon => .colon
  | .Semicolon => .semicolon
  | .Dot => .dot
  | .Equal => .equal
  | .Arrow => .arrow
  | .Slash => .slash
  | .RightShift => .rightShift
  | .LessSlash => .lessSlash
  | .Eof => .eof

def specLexeme (x : token.TokenKind × Usize) : TokenKind × Nat :=
  (specTokenKind x.1, x.2.val)

def specToken (t : token.Token) : Token :=
  ⟨specTokenKind t.kind, specSpan t.span, t.leading.val.map specTrivia, specGoal t.goal⟩

def specScan : core.result.Result token.Token error.LexError → ScanResult
  | .Ok t => .ok (specToken t)
  | .Err e => .error (specLexError e)

end seedbed_typescript
