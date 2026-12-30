import Spec.Rust.Block
import Spec.Rust.Token
import Spec.Rust.Whitespace

namespace Spec.Rust

def triviaToken (src : Source) (pos : Nat) : Except LexError (Option Token) :=
  let stop := whitespaceEnd src pos
  if stop = pos then
    match lineComment src pos with
    | .error i => .error ⟨.bareCr, i, i + 1⟩
    | .ok (some (style, next)) => .ok (some ⟨.line style, pos, next⟩)
    | .ok none =>
      match blockComment src pos with
      | .error (.bareCr i) => .error ⟨.bareCr, i, i + 1⟩
      | .error (.unterminated style i) => .error ⟨.unterminated style, i, src.length⟩
      | .ok (some (style, next)) => .ok (some ⟨.block style, pos, next⟩)
      | .ok none => .ok none
  else .ok (some ⟨.whitespace, pos, stop⟩)

example : triviaToken [47, 47, 47, 13, 10] 0 = .ok (some ⟨.line .outer, 0, 3⟩) := by rfl

example : triviaToken [47, 47, 47, 13, 10] 3 = .ok (some ⟨.whitespace, 3, 5⟩) := by rfl

example : triviaToken [47, 47, 33, 13, 13, 10] 0 = .error ⟨.bareCr, 3, 4⟩ := by rfl

example : triviaToken [120, 47, 42, 42, 13] 1 = .error ⟨.unterminated .outer, 1, 5⟩ := by rfl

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
