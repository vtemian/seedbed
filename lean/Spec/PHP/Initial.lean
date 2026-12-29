import Spec.PHP.Tags

namespace Spec.PHP.Initial

inductive Kind where
  | html | openTag | echoTag | closeTag | whitespace
  | echo | integer | plus | star | semicolon | eof
  deriving DecidableEq, Repr

structure Token where
  kind : Kind
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

def outside (src : Source) : Kind × Nat :=
  match opening src with
  | some (.php, n) => (.openTag, n)
  | some (.echo, n) => (.echoTag, n)
  | none => (.html, htmlWidth src)

def boundary : Source → Bool
  | [] => true
  | b :: bs => space b || b == 43 || b == 42 || b == 59 || (closing (b :: bs)).isSome

def inside (src : Source) : Option (Kind × Nat) :=
  match closing src with
  | some n => some (.closeTag, n)
  | none =>
    match src with
    | [] => none
    | 43 :: rest => if [43, 61].contains (rest.headD 0) then none else some (.plus, 1)
    | 42 :: rest => if [42, 61].contains (rest.headD 0) then none else some (.star, 1)
    | 59 :: _ => some (.semicolon, 1)
    | b :: rest =>
      if space b then some (.whitespace, (src.takeWhile space).length)
      else if 48 ≤ b ∧ b ≤ 57 ∧ boundary rest then some (.integer, 1)
      else if (src.take 4).map (fun c => c ||| 32) = [101, 99, 104, 111] ∧ boundary (src.drop 4)
      then some (.echo, 4)
      else none

def scan (src : Source) (pos : Nat) (script : Bool) : Option (List Token) := do
  if src.isEmpty then return [⟨.eof, pos, pos⟩]
  let (k, n) ← if script then inside src else some (outside src)
  if _h : 0 < n ∧ n ≤ src.length then
    let tail ← scan (src.drop n) (pos + n) (k != .html && k != .closeTag)
    return ⟨k, pos, pos + n⟩ :: tail
  else none
termination_by src.length
decreasing_by
  rw [List.length_drop]
  exact Nat.sub_lt (Nat.lt_of_lt_of_le _h.1 _h.2) _h.1

def terminal (t : Token) : Option Token :=
  match t.kind with
  | .openTag | .whitespace => none
  | .echoTag => some { t with kind := .echo }
  | .closeTag => some { t with kind := .semicolon }
  | _ => some t

inductive Product where
  | number (pos : Nat)
  | times (lhs : Product) (star rhs : Nat)
  deriving DecidableEq, Repr

inductive Expression where
  | term (value : Product)
  | add (lhs : Expression) (plus : Nat) (rhs : Product)
  deriving DecidableEq, Repr

inductive Statement where
  | html (start stop : Nat)
  | empty (start stop : Nat)
  | echo (start stop : Nat) (value : Expression) (semiStart semiStop : Nat)
  deriving DecidableEq, Repr

def Product.tokens : Product → List Token
  | .number i => [⟨.integer, i, i + 1⟩]
  | .times lhs op rhs => lhs.tokens ++ [⟨.star, op, op + 1⟩, ⟨.integer, rhs, rhs + 1⟩]

def Expression.tokens : Expression → List Token
  | .term value => value.tokens
  | .add lhs op rhs => lhs.tokens ++ [⟨.plus, op, op + 1⟩] ++ rhs.tokens

def Statement.tokens : Statement → List Token
  | .html i j => [⟨.html, i, j⟩]
  | .empty i j => [⟨.semicolon, i, j⟩]
  | .echo i j expr a b => ⟨.echo, i, j⟩ :: (expr.tokens ++ [⟨.semicolon, a, b⟩])

def derives (src : Source) (tree : List Statement) : Prop :=
  (scan src 0 false).map (·.filterMap terminal) =
    some (tree.flatMap Statement.tokens ++ [⟨.eof, src.length, src.length⟩])

end Spec.PHP.Initial
