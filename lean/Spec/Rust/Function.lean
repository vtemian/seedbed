import Spec.Rust.Cursor
import Spec.Rust.Spelling

namespace Spec.Rust

structure Span where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

def Token.span (t : Token) : Span := ⟨t.start, t.stop⟩

namespace Initial

inductive Terminal where
  | keywordFn | nameMain | openParen | closeParen | openBrace | closeBrace | eof
  deriving DecidableEq, Repr

inductive Error where
  | lexical (e : LexError)
  | expected (want : Terminal) (found : Span)
  | invalidStream
  deriving DecidableEq, Repr

structure Function where
  keyword : Span
  name : Span
  parameters : Span
  body : Span
  deriving DecidableEq, Repr

structure File where
  tokens : List Token
  item : Function
  eof : Span
  deriving DecidableEq, Repr

def Function.span (f : Function) : Span := ⟨f.keyword.start, f.body.stop⟩

def File.span (f : File) : Span := ⟨0, f.eof.stop⟩

def accepts (src : Source) (kind : TokenKind) (span : Span) : Terminal → Bool
  | .keywordFn => kind == .word && spells src span.start span.stop [102, 110]
  | .nameMain => kind == .word && spells src span.start span.stop [109, 97, 105, 110]
  | .openParen => kind == .openParen
  | .closeParen => kind == .closeParen
  | .openBrace => kind == .openBrace
  | .closeBrace => kind == .closeBrace
  | .eof => kind == .eof

def demand (src : Source) (ts : List Token) (want : Terminal) :
    Except Error (Span × List Token) :=
  match ts with
  | [] => .error .invalidStream
  | t :: rest =>
    if t.start ≤ t.stop then
      if accepts src t.kind t.span want then .ok (t.span, rest)
      else .error (.expected want t.span)
    else .error .invalidStream

def grammar : List Terminal :=
  [.keywordFn, .nameMain, .openParen, .closeParen, .openBrace, .closeBrace, .eof]

def readSequence (src : Source) (ts : List Token) : List Terminal → Except Error (List Span)
  | [] => .ok []
  | w :: ws =>
    match demand src ts w with
    | .error e => .error e
    | .ok (s, rest) => (readSequence src rest ws).map (s :: ·)

def file (ts : List Token) : List Span → Except Error File
  | [kw, name, lp, rp, lb, rb, eof] =>
    .ok ⟨ts, ⟨kw, name, ⟨lp.start, rp.stop⟩, ⟨lb.start, rb.stop⟩⟩, eof⟩
  | _ => .error .invalidStream

def parseInitial (src : Source) (maxIndex limit : Nat) : Except Error File :=
  match tokenizeInitial src maxIndex limit with
  | .error e => .error (.lexical e)
  | .ok ts =>
    match readSequence src (visibleSuffix ts 0) grammar with
    | .error e => .error e
    | .ok spans => file ts spans

example : (parseInitial [102, 110, 32, 109, 97, 105, 110, 40, 41, 32, 123, 125] 1024 9).map
    (fun f => (f.span, f.item, f.eof)) =
    .ok (⟨0, 12⟩, ⟨⟨0, 2⟩, ⟨3, 7⟩, ⟨7, 9⟩, ⟨10, 12⟩⟩, ⟨12, 12⟩) := by rfl

example : (parseInitial [47, 42, 42, 47, 102, 110, 47, 47, 13, 10, 109, 97, 105, 110, 40,
    32, 41, 123, 47, 42, 42, 47, 125, 10] 1024 32).map (·.item) =
    .ok ⟨⟨4, 6⟩, ⟨10, 14⟩, ⟨14, 17⟩, ⟨17, 23⟩⟩ := by rfl

example : parseInitial [102, 110, 32, 102, 40, 41, 123, 125] 1024 9 =
    .error (.expected .nameMain ⟨3, 4⟩) := by rfl

example : parseInitial [102, 110, 32, 109, 97, 105, 110, 40, 41, 123, 13, 10] 1024 9 =
    .error (.expected .closeBrace ⟨12, 12⟩) := by rfl

example : parseInitial [102, 110, 32, 109, 97, 105, 110, 40, 41, 123, 125, 120] 1024 9 =
    .error (.expected .eof ⟨11, 12⟩) := by rfl

example : parseInitial [41, 47, 42] 1024 9 =
    .error (.lexical ⟨.unterminated .ordinary, 1, 3⟩) := by rfl

example : parseInitial [] 1024 0 = .error (.lexical ⟨.tokenLimit, 0, 0⟩) := by rfl

end Initial
end Spec.Rust
