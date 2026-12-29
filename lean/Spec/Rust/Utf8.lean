import Spec.Lexical.SourceCharacter
import Spec.Rust.Input

namespace Spec.Rust

def decodeAt (src : Source) (pos : Nat) : Option (Nat × Nat) :=
  Lexical.decode (src.drop pos)

def tailByte (src : Source) (pos : Nat) : Nat :=
  src.getD pos 0

def continuation (b : Nat) : Prop :=
  0x80 ≤ b ∧ b ≤ 0xBF

def secondAllowed (a b : Nat) : Prop :=
  continuation b ∧
    (a = 0xE0 → 0xA0 ≤ b) ∧ (a = 0xED → b ≤ 0x9F) ∧
    (a = 0xF0 → 0x90 ≤ b) ∧ (a = 0xF4 → b ≤ 0x8F)

example : decodeAt [0, 0x80] 0 = some (0, 1) := by decide

example : decodeAt [0, 0x80] 1 = none := by decide

example : decodeAt [0, 0xF4, 0x8F, 0xBF, 0xBF] 1 = some (0x10FFFF, 4) := by decide

example : decodeAt [0xED, 0xA0, 0x80] 0 = none := by decide

end Spec.Rust
