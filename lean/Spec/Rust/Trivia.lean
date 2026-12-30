import Spec.Rust.Block
import Spec.Rust.Whitespace

namespace Spec.Rust

def triviaStep (src : Source) (pos : Nat) : Nat :=
  let stop := whitespaceEnd src pos
  if stop = pos then
    match lineComment src pos with
    | .ok (some (.ordinary, next)) => next
    | _ =>
      match blockComment src pos with
      | .ok (some (.ordinary, next)) => next
      | _ => pos
  else stop

def triviaEnd (src : Source) (pos : Nat) : Nat :=
  let next := triviaStep src pos
  if _h : src.length - next < src.length - pos then triviaEnd src next else pos
termination_by src.length - pos
decreasing_by exact _h

inductive TriviaPrefix (src : Source) : Nat → Nat → Prop
  | empty (pos) : TriviaPrefix src pos pos
  | cons {pos next stop} (h : triviaStep src pos = next) (hp : pos < next)
      (rest : TriviaPrefix src next stop) : TriviaPrefix src pos stop

example : triviaStep [47, 42, 42, 47, 91] 0 = 4 := by rfl

example : triviaStep [47, 47, 33, 10] 0 = 0 := by rfl

end Spec.Rust
