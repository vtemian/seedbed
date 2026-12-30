import Spec.PHP.Examples
import Spec.PHP.Parse

namespace Spec.PHP.Initial

private def sumPrefix : SumLeft → List Token
  | none => []
  | some (e, op) => e.tokens ++ [⟨.plus, op, op + 1⟩]

private def productPrefix : ProductLeft → List Token
  | none => []
  | some (p, op) => p.tokens ++ [⟨.star, op, op + 1⟩]

private def Phase.tokens : Phase → List Token
  | .top => []
  | .operand i j l p => ⟨.echo, i, j⟩ :: (sumPrefix l ++ productPrefix p)
  | .value i j l p => ⟨.echo, i, j⟩ :: (sumPrefix l ++ p.tokens)

private def State.tokens (s : State) : List Token :=
  s.done.flatMap Statement.tokens ++ s.phase.tokens

private theorem productOf_tokens (l : ProductLeft) (i : Nat) :
    (productOf l i).tokens = productPrefix l ++ [⟨.integer, i, i + 1⟩] := by
  cases l <;> simp [productOf, Product.tokens, productPrefix]

private theorem expressionOf_tokens (l : SumLeft) (p : Product) :
    (expressionOf l p).tokens = sumPrefix l ++ p.tokens := by
  cases l <;> simp [expressionOf, Expression.tokens, sumPrefix]

theorem advance_tokens {s s' : State} {t : Token} (ok : advance s t = .ok s') :
    s'.tokens = s.tokens ++ [t] := by
  obtain ⟨done, q⟩ := s
  obtain ⟨k, start, stop⟩ := t
  cases q with
  | top =>
    cases k <;> simp [advance] at ok <;> subst s' <;>
      simp [State.tokens, Phase.tokens, Statement.tokens, sumPrefix, productPrefix]
  | operand i j l p =>
    simp only [advance] at ok
    split at ok
    next h =>
      obtain ⟨rfl, rfl⟩ := h
      cases ok
      simp [State.tokens, Phase.tokens, productOf_tokens]
    next => contradiction
  | value i j l p =>
    cases k <;> by_cases hw : stop = start + 1 <;> simp [advance, hw] at ok
    all_goals
      cases ok
      simp [State.tokens, Phase.tokens, Statement.tokens, expressionOf_tokens, sumPrefix,
        productPrefix, hw]

theorem run_sound {endPos : Nat} {s : State} {ts : List Token} {tree : List Statement}
    (ok : run endPos s ts = .ok tree) :
    s.tokens ++ ts = tree.flatMap Statement.tokens ++ [eof endPos] := by
  induction ts generalizing s with
  | nil => contradiction
  | cons t ts ih =>
    rw [run] at ok
    split at ok
    next h =>
      obtain ⟨rfl, rfl⟩ := h
      rw [finish] at ok
      split at ok
      next top =>
        cases ok
        simp [State.tokens, top, Phase.tokens]
      next => contradiction
    next =>
      cases ha : advance s t with
      | error => simp [ha, Except.bind] at ok
      | ok s' =>
        rw [ha] at ok
        have h := ih (s := s') ok
        simpa [advance_tokens ha] using h

private def parts : Expression → SumLeft × Product
  | .term p => (none, p)
  | .add e op p => (some (e, op), p)

private theorem parts_expr (e : Expression) :
    expressionOf (parts e).1 (parts e).2 = e := by
  cases e <;> rfl

variable (n : Nat) (done : List Statement) (i j : Nat)

theorem run_product (l : SumLeft) (p : Product) (tail : List Token) :
    run n ⟨done, .operand i j l none⟩ (p.tokens ++ tail) =
      run n ⟨done, .value i j l p⟩ tail := by
  induction p generalizing tail with
  | number => simp [Product.tokens, run, eof, advance, Except.bind, productOf]
  | times p op r ih =>
    rw [Product.tokens, List.append_assoc, ih]
    simp [run, eof, advance, Except.bind, productOf]

theorem run_expression (e : Expression) (tail : List Token) :
    run n ⟨done, .operand i j none none⟩ (e.tokens ++ tail) =
      run n ⟨done, .value i j (parts e).1 (parts e).2⟩ tail := by
  induction e generalizing tail with
  | term p => exact run_product n done i j none p tail
  | add e op p ih =>
    rw [Expression.tokens, List.append_assoc, List.append_assoc, ih]
    rw [show parts (.add e op p) = (some (e, op), p) by rfl]
    simp [run, eof, advance, Except.bind, parts_expr, run_product]

theorem run_statement (stmt : Statement) (tail : List Token) :
    run n ⟨done, .top⟩ (stmt.tokens ++ tail) =
      run n ⟨done ++ [stmt], .top⟩ tail := by
  cases stmt <;>
    simp [Statement.tokens, run, eof, advance, Except.bind, run_expression, parts_expr]

theorem run_complete (tree : List Statement) :
    run n ⟨done, .top⟩ (tree.flatMap Statement.tokens ++ [eof n]) = .ok (done ++ tree) := by
  induction tree generalizing done with
  | nil => simp [run, eof, finish]
  | cons t ts ih =>
    rw [List.flatMap_cons, List.append_assoc, run_statement, ih]
    simp

theorem parse_iff (src : Source) (tree : List Statement) :
    parse src = .ok tree ↔ derives src tree := by
  unfold parse derives
  cases h : (scan src 0 false).map (·.filterMap terminal) with
  | none => simp
  | some ts =>
    constructor
    · intro hr
      have hs := run_sound (s := ⟨[], .top⟩) (ts := ts) (endPos := src.length) hr
      simpa [State.tokens, Phase.tokens, eof] using hs
    · intro hs
      rw [Option.some.inj hs]
      exact run_complete src.length [] tree

theorem error_excludes {src : Source} {e : Error} (h : parse src = .error e)
    (tree : List Statement) : ¬ derives src tree := by
  rw [← parse_iff, h]
  simp

theorem derives_unique {src : Source} {a b : List Statement}
    (ha : derives src a) (hb : derives src b) : a = b :=
  Except.ok.inj (((parse_iff src a).mpr ha).symm.trans ((parse_iff src b).mpr hb))

example : parse ("A<?php echo 1 + 2 * 3; ?>B".toList.map Char.toNat) =
    .ok [.html 0 1, .echo 7 11 (.add (.term (.number 12)) 14 (.times (.number 16) 18 20)) 21 22,
      .empty 23 25, .html 25 26] := (parse_iff _ _).mpr mixed_file

example : parse ("A<?=1+2*3?>\r\nB".toList.map Char.toNat) =
    .ok [.html 0 1, .echo 1 4 (.add (.term (.number 4)) 5 (.times (.number 6) 7 8)) 9 13,
      .html 13 14] := (parse_iff _ _).mpr echo_tag

example : parse ("<?=?>".toList.map Char.toNat) =
    .error (.unexpected .integer ⟨.semicolon, 3, 5⟩) := by
  have h : scan ("<?=?>".toList.map Char.toNat) 0 false =
      some [⟨.echoTag, 0, 3⟩, ⟨.closeTag, 3, 5⟩, eof 5] := by decide +kernel
  rw [parse, h]
  rfl

example : parse ("<?=1".toList.map Char.toNat) =
    .error (.unexpected .operatorOrEnd ⟨.eof, 4, 4⟩) := by
  have h : scan ("<?=1".toList.map Char.toNat) 0 false =
      some [⟨.echoTag, 0, 3⟩, ⟨.integer, 3, 4⟩, eof 4] := by decide +kernel
  rw [parse, h]
  rfl

example : parse ("<?=10?>".toList.map Char.toNat) = .error .unsupported := by
  have h : scan ("<?=10?>".toList.map Char.toNat) 0 false = none := by decide +kernel
  rw [parse, h]
  rfl

end Spec.PHP.Initial
