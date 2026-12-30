import Spec.Rust.Validation

namespace Spec.Rust

def readCharacter (src : Source) (pos : Nat) : Except Nat (Option (Nat × Nat)) :=
  if pos = src.length then .ok none
  else
    match decodeAt src pos with
    | none => .error pos
    | some (c, width) =>
      let next := pos + width
      if c = 13 ∧ src[next]? = some 10 then .ok (some (10, next + 1))
      else .ok (some (c, next))

def characters (src : Source) : List Nat :=
  normalize ((Lexical.characters src).map Prod.fst)

example : readCharacter [13, 13, 10] 0 = .ok (some (13, 1)) := by rfl

example : readCharacter [13, 13, 10] 1 = .ok (some (10, 3)) := by rfl

example : readCharacter [13, 13, 10] 3 = .ok none := by rfl

example : readCharacter [13, 13, 10] 4 = .error 4 := by rfl

end Spec.Rust
