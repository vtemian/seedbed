import Spec.Rust.Token

namespace Spec.Rust

def significant : TokenKind → Bool
  | .bom | .shebang | .whitespace | .line .ordinary | .block .ordinary => false
  | .line .inner | .line .outer | .block .inner | .block .outer
  | .word | .openParen | .closeParen | .openBracket | .closeBracket
  | .openBrace | .closeBrace | .eof => true

def nextSignificant (ts : List Token) (pos : Nat) : Nat :=
  pos + (ts.drop pos).findIdx (significant ∘ Token.kind)

def visibleSuffix (ts : List Token) (pos : Nat) : List Token :=
  (ts.drop pos).filter (significant ∘ Token.kind)

example : nextSignificant [⟨.bom, 0, 3⟩, ⟨.shebang, 3, 6⟩, ⟨.block .ordinary, 6, 10⟩,
    ⟨.line .outer, 10, 13⟩, ⟨.eof, 13, 13⟩] 0 = 3 := by decide

example : visibleSuffix [⟨.word, 0, 2⟩, ⟨.whitespace, 2, 3⟩, ⟨.block .inner, 3, 8⟩,
    ⟨.eof, 8, 8⟩] 1 = [⟨.block .inner, 3, 8⟩, ⟨.eof, 8, 8⟩] := by decide

example : nextSignificant [⟨.line .ordinary, 0, 2⟩] 0 = 1 := by decide

example : nextSignificant [] 4 = 4 := by decide

end Spec.Rust
