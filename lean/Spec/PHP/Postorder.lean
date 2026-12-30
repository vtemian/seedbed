import Spec.PHP.Derivation

namespace Spec.PHP.Initial

inductive Row where
  | html (start stop : Nat)
  | empty (start stop : Nat)
  | header (start stop : Nat)
  | number (pos : Nat)
  | times (star rhs : Nat)
  | add (plus : Nat)
  | echo (start stop : Nat)
  deriving DecidableEq, Repr

def Product.post : Product → List Row
  | .number i => [.number i]
  | .times p op rhs => p.post ++ [.times op rhs]

def Expression.post : Expression → List Row
  | .term p => p.post
  | .add e op p => e.post ++ p.post ++ [.add op]

def Statement.post : Statement → List Row
  | .html i j => [.html i j]
  | .empty i j => [.empty i j]
  | .echo i j e a b => .header i j :: (e.post ++ [.echo a b])

def encode (tree : List Statement) : List Row := tree.flatMap Statement.post

private inductive Frame where
  | header (start stop : Nat)
  | value (e : Expression)

private def replay (done : List Statement) (stack : List Frame) : List Row → Option (List Statement)
  | [] => if stack.isEmpty then some done.reverse else none
  | row :: tail =>
    match row, stack with
    | .html i j, [] => replay (.html i j :: done) [] tail
    | .empty i j, [] => replay (.empty i j :: done) [] tail
    | .header i j, [] => replay done [.header i j] tail
    | .number i, st => replay done (.value (.term (.number i)) :: st) tail
    | .times op rhs, .value (.term p) :: st =>
      replay done (.value (.term (.times p op rhs)) :: st) tail
    | .add op, .value (.term p) :: .value e :: st =>
      replay done (.value (.add e op p) :: st) tail
    | .echo a b, [.value e, .header i j] => replay (.echo i j e a b :: done) [] tail
    | _, _ => none

def decode (rows : List Row) : Option (List Statement) := replay [] [] rows

private theorem replay_product (done : List Statement) (stack : List Frame)
    (p : Product) (tail : List Row) :
    replay done stack (p.post ++ tail) = replay done (.value (.term p) :: stack) tail := by
  induction p generalizing tail with
  | number => rfl
  | times p op rhs ih =>
    rw [Product.post, List.append_assoc, ih]
    rfl

private theorem replay_expression (done : List Statement) (stack : List Frame)
    (e : Expression) (tail : List Row) :
    replay done stack (e.post ++ tail) = replay done (.value e :: stack) tail := by
  induction e generalizing tail with
  | term p => exact replay_product done stack p tail
  | add e op p ih =>
    rw [Expression.post, List.append_assoc, List.append_assoc, ih, replay_product]
    rfl

private theorem replay_statement (done : List Statement) (s : Statement) (tail : List Row) :
    replay done [] (s.post ++ tail) = replay (s :: done) [] tail := by
  cases s with
  | html | empty => rfl
  | echo i j e a b =>
    rw [Statement.post, List.cons_append, List.append_assoc, replay, replay_expression]
    rfl

private theorem replay_tree (done tree : List Statement) :
    replay done [] (encode tree) = some (done.reverse ++ tree) := by
  induction tree generalizing done with
  | nil => simp [encode, replay]
  | cons s ss ih =>
    change replay done [] (s.post ++ encode ss) = _
    rw [replay_statement, ih]
    simp

theorem decode_encode (tree : List Statement) : decode (encode tree) = some tree :=
  replay_tree [] tree

private def Frame.post : Frame → List Row
  | .header i j => [.header i j]
  | .value e => e.post

private theorem replay_sound {done tree : List Statement} {stack : List Frame} {rows : List Row}
    (ok : replay done stack rows = some tree) :
    encode tree = encode done.reverse ++ stack.reverse.flatMap Frame.post ++ rows := by
  induction rows generalizing done stack with
  | nil =>
    cases stack with
    | nil =>
      have h : done.reverse = tree := Option.some.inj ok
      simp [h]
    | cons => contradiction
  | cons r rs ih =>
    rw [replay.eq_def] at ok
    dsimp only at ok
    split at ok
    all_goals try contradiction
    all_goals
      have h := ih ok
      simpa [encode, Frame.post, Statement.post, Expression.post, Product.post] using h

theorem decode_iff {rows : List Row} {tree : List Statement} :
    decode rows = some tree ↔ rows = encode tree := by
  constructor
  · intro h
    exact (replay_sound (done := []) (stack := []) (rows := rows) h).symm
  · rintro rfl
    exact decode_encode tree

theorem encode_injective {a b : List Statement} (eq : encode a = encode b) : a = b := by
  have h := congrArg decode eq
  simpa [decode_encode] using h

theorem Product.post_length (p : Product) : p.post.length ≤ p.tokens.length := by
  induction p with
  | number => exact Nat.le_refl _
  | times p op rhs ih =>
    simp only [Product.post, Product.tokens, List.length_append, List.length_cons, List.length_nil]
    exact Nat.add_le_add ih (by decide)

theorem Expression.post_length (e : Expression) : e.post.length ≤ e.tokens.length := by
  induction e with
  | term p => exact p.post_length
  | add e op p ih =>
    simp only [Expression.post, Expression.tokens, List.length_append, List.length_singleton]
    rw [Nat.add_right_comm e.tokens.length]
    exact Nat.add_le_add_right (Nat.add_le_add ih p.post_length) 1

theorem Statement.post_length (s : Statement) : s.post.length ≤ s.tokens.length := by
  cases s with
  | html | empty => exact Nat.le_refl _
  | echo i j e a b =>
    simp only [Statement.post, Statement.tokens, List.length_cons, List.length_append]
    exact Nat.succ_le_succ (Nat.add_le_add_right e.post_length _)

theorem encode_length (tree : List Statement) :
    (encode tree).length ≤ (tree.flatMap Statement.tokens).length := by
  induction tree with
  | nil => exact Nat.le_refl _
  | cons s ss ih =>
    simp only [encode, List.flatMap_cons, List.length_append]
    exact Nat.add_le_add s.post_length ih

example : decode [.html 0 1, .header 7 11, .number 12, .number 16, .times 18 20, .add 14,
    .echo 21 22, .empty 23 25, .html 25 26] =
    some [.html 0 1, .echo 7 11 (.add (.term (.number 12)) 14 (.times (.number 16) 18 20)) 21 22,
      .empty 23 25, .html 25 26] := by decide

example : decode [.header 0 3, .echo 3 5] = none := by decide
example : decode [.header 0 3, .number 3, .add 4, .echo 5 7] = none := by decide
example : decode [.header 0 3, .number 3] = none := by decide

end Spec.PHP.Initial
