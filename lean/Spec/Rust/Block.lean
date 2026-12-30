import Spec.Rust.Input

namespace Spec.Rust

def afterPair (src : Source) (pos a b : Nat) : Option Nat :=
  if src[pos]? = some a ∧ src[pos + 1]? = some b then some (pos + 2) else none

def blockWidth : Source → Nat → Option Nat
  | [], _ => none
  | [_], _ => none
  | x :: y :: rest, depth =>
    if x = 47 ∧ y = 42 then (blockWidth rest (depth + 1)).map (2 + ·)
    else if x = 42 ∧ y = 47 then
      if depth = 0 then some 2 else (blockWidth rest (depth - 1)).map (2 + ·)
    else (blockWidth (y :: rest) depth).map (1 + ·)

def blockEnd (src : Source) (pos depth : Nat) : Option Nat :=
  (blockWidth (src.drop pos) depth).map (pos + ·)

example : blockEnd [47, 42, 42, 47, 42, 47] 2 0 = some 4 := by rfl

example : blockEnd [47, 42, 47, 42, 42, 47, 42, 47] 2 0 = some 8 := by rfl

example : blockEnd [47, 42, 47, 42, 47] 2 0 = none := by rfl

end Spec.Rust
