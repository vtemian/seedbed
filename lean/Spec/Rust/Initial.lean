import Spec.Rust.Trivia
import Spec.Rust.Word

namespace Spec.Rust

def delimiter : Nat → Option TokenKind
  | 40 => some .openParen
  | 41 => some .closeParen
  | 91 => some .openBracket
  | 93 => some .closeBracket
  | 123 => some .openBrace
  | 125 => some .closeBrace
  | _ => none

def scanInitial (src : Source) (pos : Nat) : Except LexError (Option Token) :=
  match src[pos]? with
  | none => if pos = src.length then .ok (some ⟨.eof, pos, pos⟩) else .ok none
  | some byte =>
    match delimiter byte with
    | some kind => .ok (some ⟨kind, pos, pos + 1⟩)
    | none =>
      let stop := asciiWordEnd src pos true
      if stop = pos then triviaToken src pos else .ok (some ⟨.word, pos, stop⟩)

example : scanInitial [102, 110, 40] 0 = .ok (some ⟨.word, 0, 2⟩) := by rfl

example : scanInitial [102, 110, 40] 2 = .ok (some ⟨.openParen, 2, 3⟩) := by rfl

example : scanInitial [102, 110, 40] 3 = .ok (some ⟨.eof, 3, 3⟩) := by rfl

example : scanInitial [102, 110, 40] 4 = .ok none := by rfl

example : scanInitial [47, 42] 0 = .error ⟨.unterminated .ordinary, 0, 2⟩ := by rfl

end Spec.Rust
