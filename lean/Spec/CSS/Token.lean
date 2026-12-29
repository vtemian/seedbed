import Spec.CSS.Run
import Spec.CSS.Stream

namespace Spec.CSS

def punctuation (c : Nat) : Kind :=
  if c = 40 then .openParen
  else if c = 41 then .closeParen
  else if c = 91 then .openBracket
  else if c = 93 then .closeBracket
  else if c = 123 then .openBrace
  else if c = 125 then .closeBrace
  else if c = 58 then .colon
  else if c = 59 then .semicolon
  else if c = 44 then .comma
  else .delim

def fallbackToken (src : Source) (p : Nat) : Token :=
  let first := peek src p
  if first.value = 0 then eof src.length
  else if whitespace first.value then ⟨.whitespace, p, runEnd src first.next .spaces⟩
  else ⟨punctuation first.value, p, first.next⟩

theorem punctuation_live (c : Nat) : punctuation c ≠ .eof := by
  unfold punctuation
  repeat (split <;> try decide)

theorem fallbackToken_eof {src : Source} {p : Nat} (h : src.length ≤ p) :
    fallbackToken src p = eof src.length := by
  rw [fallbackToken, peek_end h]
  rfl

example : fallbackToken [13, 10, 9, 12, 32, 33] 0 = ⟨.whitespace, 0, 5⟩ := by decide +kernel
example : fallbackToken [58, 59] 1 = ⟨.semicolon, 1, 2⟩ := by decide
example : fallbackToken [0xC2, 0xA0] 0 = ⟨.delim, 0, 2⟩ := by decide
example : fallbackToken [33] 3 = eof 1 := by decide

end Spec.CSS
