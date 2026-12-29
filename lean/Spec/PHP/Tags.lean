namespace Spec.PHP

abbrev Source := List Nat

def readByte (src : Source) (pos : Nat) : Option Nat := src[pos]?

def space (b : Nat) : Bool := b == 32 || b == 9 || b == 10 || b == 13

def newline : Source → Nat
  | 13 :: 10 :: _ => 2
  | 13 :: _ | 10 :: _ => 1
  | _ => 0

def tagGap : Source → Option Nat
  | [] => some 0
  | 32 :: _ | 9 :: _ => some 1
  | rest => if newline rest = 0 then none else some (newline rest)

inductive Opening where
  | php
  | echo
  deriving DecidableEq, Repr

def opening : Source → Option (Opening × Nat)
  | 60 :: 63 :: 61 :: _ => some (.echo, 3)
  | 60 :: 63 :: p :: h :: q :: rest =>
    if (p == 80 || p == 112) && (h == 72 || h == 104) && (q == 80 || q == 112)
    then (tagGap rest).map fun n => (.php, 5 + n)
    else none
  | _ => none

def closing : Source → Option Nat
  | 63 :: 62 :: rest => some (2 + newline rest)
  | _ => none

def htmlWidth : Source → Nat
  | [] => 0
  | b :: bs => if (opening (b :: bs)).isSome then 0 else (htmlWidth bs).succ

theorem htmlWidth_le (src : Source) : htmlWidth src ≤ src.length := by
  induction src with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    rw [htmlWidth, List.length_cons]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ ih

theorem before_opening {src : Source} {i : Nat} (h : i < htmlWidth src) :
    opening (src.drop i) = none := by
  induction src generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons b bs ih =>
    rw [htmlWidth] at h
    split at h
    · exact False.elim (Nat.not_lt_zero _ h)
    next no =>
      cases i with
      | zero => exact Option.not_isSome_iff_eq_none.mp no
      | succ i => exact ih (Nat.lt_of_succ_lt_succ h)

theorem at_opening (src : Source) :
    htmlWidth src = src.length ∨ (opening (src.drop (htmlWidth src))).isSome = true := by
  induction src with
  | nil => exact .inl rfl
  | cons b bs ih =>
    rw [htmlWidth]
    split
    next yes => exact .inr yes
    next =>
      rcases ih with h | h
      · exact .inl (congrArg Nat.succ h)
      · exact .inr h

end Spec.PHP
