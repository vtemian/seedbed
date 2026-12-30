import Spec.Rust.Utf8

namespace Spec.Rust

def encoded (src : Source) : Prop :=
  ∃ scalars : List Nat, (∀ c ∈ scalars, Lexical.scalar_value c = true) ∧
    src = scalars.flatMap Lexical.utf8

def prefixBytes (src : Source) : Nat :=
  ((Lexical.characters src).map Prod.snd).sum

def validateFrom (src : Source) (pos : Nat) : Option Nat :=
  let stop := pos + prefixBytes (src.drop pos)
  if stop < src.length then some stop else none

def validateUtf8 (src : Source) : Option Nat :=
  validateFrom src 0

example : validateUtf8 [] = none := by decide

example : validateUtf8 [0xEF, 0xBB, 0xBF, 0xCE, 0xBB, 0, 13, 10] = none := by decide

example : validateUtf8 [0xEF, 0xBB, 0xBF, 0xCE, 0xBB, 0xE2, 0x82] = some 5 := by decide

example : validateUtf8 [0xC0, 0x80] = some 0 := by decide

end Spec.Rust
