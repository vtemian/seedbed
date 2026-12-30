import Spec.Rust.Initial
import Spec.Rust.Shebang

namespace Spec.Rust

def streamToken (src : Source) (header : Nat × Nat) (pos : Nat) : Except LexError Token :=
  if pos < header.1 then .ok ⟨.bom, pos, header.1⟩
  else if pos < header.2 then .ok ⟨.shebang, pos, header.2⟩
  else
    match scanInitial src pos with
    | .error e => .error e
    | .ok (some t) => .ok t
    | .ok none =>
      match readCharacter src pos with
      | .ok (some (_, stop)) => .error ⟨.unsupported, pos, stop⟩
      | _ => .error ⟨.invalidUtf8, pos, pos + 1⟩

def streamFrom (src : Source) (header : Nat × Nat) : Nat → Nat → Except LexError (List Token)
  | pos, 0 => .error ⟨.tokenLimit, pos, pos⟩
  | pos, n + 1 =>
    match streamToken src header pos with
    | .error e => .error e
    | .ok t =>
      if pos = src.length then .ok [t]
      else (streamFrom src header t.stop n).map (t :: ·)

def tokenizeInitial (src : Source) (maxIndex limit : Nat) : Except LexError (List Token) :=
  if src.length > 0xFFFF_FFFF then .error ⟨.sourceTooLong, 0, src.length⟩
  else
    match sourcePrefix src with
    | .error i => .error ⟨.invalidUtf8, i, i + 1⟩
    | .ok header => streamFrom src header 0 (min limit (maxIndex / 32))

def Token.bytes (src : Source) (t : Token) : Source :=
  (src.drop t.start).take (t.stop - t.start)

def Token.Advances (t : Token) (size pos : Nat) : Prop :=
  t.start = pos ∧ pos < t.stop ∧ t.stop ≤ size ∧ t.kind ≠ .eof

inductive Partition (size : Nat) : Nat → List Token → Prop
  | done : Partition size size [⟨.eof, size, size⟩]
  | more {pos t ts} (step : Token.Advances t size pos) (rest : Partition size t.stop ts) :
      Partition size pos (t :: ts)

example : tokenizeInitial [102, 110, 32, 109, 97, 105, 110, 40, 41, 32, 123, 125] 1024 9 =
    .ok [⟨.word, 0, 2⟩, ⟨.whitespace, 2, 3⟩, ⟨.word, 3, 7⟩, ⟨.openParen, 7, 8⟩,
      ⟨.closeParen, 8, 9⟩, ⟨.whitespace, 9, 10⟩, ⟨.openBrace, 10, 11⟩, ⟨.closeBrace, 11, 12⟩,
      ⟨.eof, 12, 12⟩] := by rfl

example : tokenizeInitial [0xEF, 0xBB, 0xBF, 47, 42, 42, 47] 96 3 =
    .ok [⟨.bom, 0, 3⟩, ⟨.block .ordinary, 3, 7⟩, ⟨.eof, 7, 7⟩] := by rfl

example : tokenizeInitial [40, 41] 96 2 = .error ⟨.tokenLimit, 2, 2⟩ := by rfl

example : tokenizeInitial [40, 41] 95 3 = .error ⟨.tokenLimit, 2, 2⟩ := by rfl

example : tokenizeInitial [47, 42, 255] 96 0 = .error ⟨.invalidUtf8, 2, 3⟩ := by rfl

example : tokenizeInitial [47, 42] 96 1 = .error ⟨.unterminated .ordinary, 0, 2⟩ := by rfl

example : tokenizeInitial [102, 0xCE, 0xBB] 96 3 = .error ⟨.unsupported, 1, 3⟩ := by rfl

end Spec.Rust
