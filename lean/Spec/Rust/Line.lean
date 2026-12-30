import Spec.Rust.Input

namespace Spec.Rust

def lineEnd (src : Source) (pos : Nat) (doc : Bool) : Except Nat Nat :=
  let bytes := normalize (src.drop pos)
  let width := (bytes.takeWhile fun x => x != 10 && (!doc || x != 13)).length
  if doc ∧ bytes[width]? = some 13 then .error (pos + width) else .ok (pos + width)

example : lineEnd [33, 13, 10] 0 true = .ok 1 := by rfl

example : lineEnd [33, 13, 13, 10] 0 true = .error 1 := by rfl

example : lineEnd [33, 13, 13, 10] 0 false = .ok 2 := by rfl

end Spec.Rust
