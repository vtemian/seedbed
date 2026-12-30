import Spec.Rust.Input

namespace Spec.Rust

def lineEnd (src : Source) (pos : Nat) (doc : Bool) : Except Nat Nat :=
  let bytes := normalize (src.drop pos)
  let width := (bytes.takeWhile fun x => x != 10 && (!doc || x != 13)).length
  if doc ∧ bytes[width]? = some 13 then .error (pos + width) else .ok (pos + width)

example : lineEnd [33, 13, 10] 0 true = .ok 1 := by rfl

example : lineEnd [33, 13, 13, 10] 0 true = .error 1 := by rfl

example : lineEnd [33, 13, 13, 10] 0 false = .ok 2 := by rfl

inductive CommentStyle where
  | ordinary
  | inner
  | outer
  deriving DecidableEq, Repr

def afterByte (src : Source) (pos byte : Nat) : Option Nat :=
  if src[pos]? = some byte then some (pos + 1) else none

def lineStyle (src : Source) (body : Nat) : CommentStyle :=
  if src[body]? = some 33 then .inner
  else if src[body]? = some 47 ∧ src[body + 1]? ≠ some 47 then .outer
  else .ordinary

def lineComment (src : Source) (pos : Nat) : Except Nat (Option (CommentStyle × Nat)) :=
  if src[pos]? = some 47 ∧ src[pos + 1]? = some 47 then
    let style := lineStyle src (pos + 2)
    match lineEnd src (pos + 2) (style != .ordinary) with
    | .error i => .error i
    | .ok stop => .ok (some (style, stop))
  else .ok none

example : lineComment [47, 47, 47, 13, 10] 0 = .ok (some (.outer, 3)) := by rfl

example : lineComment [47, 47, 33, 13, 13, 10] 0 = .error 3 := by rfl

example : lineComment [47, 47, 47, 47, 13] 0 = .ok (some (.ordinary, 5)) := by rfl

def bareCrAt (src : Source) (pos : Nat) : Bool :=
  src[pos]? == some 13 && src[pos + 1]? != some 10

def firstBareCr (src : Source) (pos stop : Nat) : Option Nat :=
  (List.range' pos (min stop src.length - pos)).find? (bareCrAt src)

example : firstBareCr [13, 10, 13, 13, 10] 0 5 = some 2 := by rfl

example : firstBareCr [13, 10] 0 1 = none := by rfl

example : firstBareCr [13] 0 100 = some 0 := by rfl

end Spec.Rust
