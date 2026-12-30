import Spec.Rust.Source
import Spec.Rust.Trivia

namespace Spec.Rust

def shebangEnd (src : Source) (start : Nat) : Nat :=
  let body := start + 2
  if src[start]? = some 35 ∧ src[start + 1]? = some 33 ∧
      src[triviaEnd src body]? ≠ some 91 then
    let stop := body + ((normalize (src.drop body)).takeWhile (· != 10)).length
    match normalizedByte src stop with
    | none => stop
    | some lf => lf.next
  else start

def sourcePrefix (src : Source) : Except Nat (Nat × Nat) :=
  match sourceStart src with
  | .error i => .error i
  | .ok start => .ok (start, shebangEnd src start)

example : shebangEnd [35, 33] 0 = 2 := by
  unfold shebangEnd
  dsimp only
  rw [triviaEnd]
  rfl

example : shebangEnd [35, 33, 13, 10, 91] 0 = 0 := by
  have h : triviaEnd [35, 33, 13, 10, 91] 2 = 4 := by
    rw [triviaEnd]
    change triviaEnd [35, 33, 13, 10, 91] 4 = 4
    rw [triviaEnd]
    rfl
  unfold shebangEnd
  dsimp only
  rw [h]
  rfl

example : sourcePrefix [0xEF, 0xBB, 0xBF, 35, 33, 13, 10, 120] = .ok (3, 7) := by
  have h : triviaEnd [0xEF, 0xBB, 0xBF, 35, 33, 13, 10, 120] 5 = 7 := by
    rw [triviaEnd]
    change triviaEnd [0xEF, 0xBB, 0xBF, 35, 33, 13, 10, 120] 7 = 7
    rw [triviaEnd]
    rfl
  change Except.ok (3, shebangEnd [0xEF, 0xBB, 0xBF, 35, 33, 13, 10, 120] 3) = _
  unfold shebangEnd
  dsimp only
  rw [h]
  rfl

example : sourcePrefix [35, 33, 0xFF] = .error 2 := by rfl

end Spec.Rust
