import Spec.Lexical.Numbers

namespace Proofs.Lexical.Model

open Spec Spec.Lexical

def shift (k : Nat) : Except Nat Nat → Except Nat Nat
  | .ok n => .ok (k + n)
  | .error n => .error (k + n)

def to_spec (i : Nat) : Except Nat Nat → Except LexError Nat
  | .ok n => .ok (i + n)
  | .error n => .error (.UnexpectedByte (i + n))

def dec_digit (x : Nat) : Bool := between '0' '9' x

def bin_digit (x : Nat) : Bool := between '0' '1' x

def oct_digit (x : Nat) : Bool := between '0' '7' x

def hex_digit (x : Nat) : Bool := between '0' '9' x || between 'a' 'f' x || between 'A' 'F' x

def run (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | [c] => if p c then 1 else 0
  | c :: d :: w => if p c then run p (d :: w) + 1 else if is '_' c && p d then run p w + 2 else 0

def groups (p : Nat → Bool) (v : List Nat) (next : List Nat → Except Nat Nat) : Except Nat Nat :=
  if is '_' (v.getD (run p v) 0) then .error (run p v) else shift (run p v) (next (v.drop (run p v)))

def end_m (v : List Nat) : Except Nat Nat :=
  if keyword_after_number v || !ascii_name_character (v.getD 0 0) then .ok 0 else .error 0

def imaginary_m (v : List Nat) : Except Nat Nat :=
  if is 'j' (v.getD 0 0) || is 'J' (v.getD 0 0) then shift 1 (end_m (v.drop 1)) else end_m v

def exponent_m (v : List Nat) : Except Nat Nat :=
  if is 'e' (v.getD 0 0) || is 'E' (v.getD 0 0) then
    if is '+' (v.getD 1 0) || is '-' (v.getD 1 0) then
      if dec_digit (v.getD 2 0) then shift 2 (groups dec_digit (v.drop 2) imaginary_m) else .error 2
    else if dec_digit (v.getD 1 0) then shift 1 (groups dec_digit (v.drop 1) imaginary_m)
    else end_m v
  else imaginary_m v

def fraction_m (v : List Nat) : Except Nat Nat :=
  if dec_digit (v.getD 0 0) then groups dec_digit v exponent_m else exponent_m v

def float_tail (x : Nat) : Bool := is '.' x || is 'e' x || is 'E' x || is 'j' x || is 'J' x

def zero_or_underscore (x : Nat) : Bool := is '0' x || is '_' x

def decimal_m (v : List Nat) : Except Nat Nat :=
  if is '_' (v.getD (run dec_digit (v.drop 1) + 1) 0) then .error (run dec_digit (v.drop 1) + 1)
  else if !float_tail (v.getD (run dec_digit (v.drop 1) + 1) 0) && is '0' (v.getD 0 0) &&
      !(v.take (run dec_digit (v.drop 1) + 1)).all zero_or_underscore then .error 0
  else if is '.' (v.getD (run dec_digit (v.drop 1) + 1) 0) then
    shift (run dec_digit (v.drop 1) + 1 + 1) (fraction_m (v.drop (run dec_digit (v.drop 1) + 1 + 1)))
  else shift (run dec_digit (v.drop 1) + 1) (exponent_m (v.drop (run dec_digit (v.drop 1) + 1)))

def digit_or_end_m (v : List Nat) : Except Nat Nat :=
  if dec_digit (v.getD 0 0) then .error 0 else end_m v

def prefixed_m (p : Nat → Bool) (v : List Nat) : Except Nat Nat :=
  if is '_' (v.getD 0 0) then
    if p (v.getD 1 0) then shift 1 (groups p (v.drop 1) digit_or_end_m) else .error 1
  else if p (v.getD 0 0) then groups p v digit_or_end_m else .error 0

def radix_of (b : Nat) : Option (Nat → Bool) :=
  if is 'b' b || is 'B' b then some bin_digit
  else if is 'o' b || is 'O' b then some oct_digit
  else if is 'x' b || is 'X' b then some hex_digit
  else none

def number_m (w : List Nat) : Except Nat Nat :=
  if is '.' (w.getD 0 0) then shift 1 (fraction_m (w.drop 1))
  else if is '0' (w.getD 0 0) then
    match radix_of (w.getD 1 0) with
    | some p => shift 2 (prefixed_m p (w.drop 2))
    | none => decimal_m w
  else decimal_m w

end Proofs.Lexical.Model
