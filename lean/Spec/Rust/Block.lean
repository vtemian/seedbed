import Spec.Rust.Line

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

inductive BlockError where
  | unterminated (style : CommentStyle) (start : Nat)
  | bareCr (pos : Nat)
  deriving DecidableEq, Repr

def blockStyle (src : Source) (body : Nat) : CommentStyle :=
  if src[body]? = some 33 then .inner
  else if src[body]? = some 42 ∧ src[body + 1]? ≠ some 42 ∧ src[body + 1]? ≠ some 47
    then .outer
  else .ordinary

def blockComment (src : Source) (pos : Nat) : Except BlockError (Option (CommentStyle × Nat)) :=
  match afterPair src pos 47 42 with
  | none => .ok none
  | some body =>
    let style := blockStyle src body
    match blockEnd src body 0 with
    | none => .error (.unterminated style pos)
    | some stop =>
      match style with
      | .ordinary => .ok (some (.ordinary, stop))
      | .inner | .outer =>
        match firstBareCr src body stop with
        | some i => .error (.bareCr i)
        | none => .ok (some (style, stop))

example : blockComment [47, 42, 42, 47] 0 = .ok (some (.ordinary, 4)) := by rfl

example : blockComment [47, 42, 42, 13] 0 = .error (.unterminated .outer 0) := by rfl

example : blockComment [47, 42, 33, 13, 42, 47] 0 = .error (.bareCr 3) := by rfl

end Spec.Rust
