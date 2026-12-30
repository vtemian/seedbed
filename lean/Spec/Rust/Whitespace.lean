import Spec.Rust.Character

namespace Spec.Rust

def whitespace (c : Nat) : Bool :=
  [9, 10, 11, 12, 13, 32, 0x85, 0x200E, 0x200F, 0x2028, 0x2029].contains c

def spaceBytes (src : Source) : Nat :=
  (((Lexical.characters src).takeWhile fun entry => whitespace entry.1).map Prod.snd).sum

def whitespaceEnd (src : Source) (pos : Nat) : Nat :=
  pos + spaceBytes (src.drop pos)

example : whitespaceEnd [0, 13, 13, 10, 0xC2, 0x85, 0xC2, 0xA0] 1 = 6 := by decide

example : whitespaceEnd [0xE2, 0x80, 0x8E, 32, 0xFF] 0 = 4 := by decide

example : whitespaceEnd [9, 10] 3 = 3 := by decide

end Spec.Rust
