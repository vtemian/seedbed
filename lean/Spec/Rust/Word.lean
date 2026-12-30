import Spec.Rust.Input

namespace Spec.Rust

def asciiWordByte (byte : Nat) (first : Bool) : Bool :=
  decide (byte = 95 ∨ 65 ≤ byte ∧ byte ≤ 90 ∨ 97 ≤ byte ∧ byte ≤ 122 ∨
    first = false ∧ 48 ≤ byte ∧ byte ≤ 57)

def asciiWordEnd (src : Source) (pos : Nat) (first : Bool) : Nat :=
  match src.drop pos with
  | [] => pos
  | byte :: rest =>
    if asciiWordByte byte first then
      pos + 1 + (rest.takeWhile fun b => asciiWordByte b false).length
    else pos

example : asciiWordEnd [102, 110, 32, 109, 97, 105, 110] 0 true = 2 := by decide

example : asciiWordEnd [95, 48, 65, 122, 95, 0xC2, 0x85] 0 true = 5 := by decide

example : asciiWordEnd [95, 48, 65] 1 true = 1 := by decide

example : asciiWordEnd [95, 48, 65] 1 false = 3 := by decide

example : asciiWordEnd [95] 2 true = 2 := by decide

end Spec.Rust
