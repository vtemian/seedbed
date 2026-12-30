import Spec.Rust.Validation

namespace Spec.Rust

def sourceStart (src : Source) : Except Nat Nat :=
  match validateUtf8 src with
  | some pos => .error pos
  | none => .ok (if src.take 3 = [0xEF, 0xBB, 0xBF] then 3 else 0)

example : sourceStart [0xEF, 0xBB, 0xBF, 0xEF, 0xBB, 0xBF] = .ok 3 := by rfl

example : sourceStart [0xEF, 0xBB, 0xBF, 0x80] = .error 3 := by rfl

end Spec.Rust
