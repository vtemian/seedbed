import Spec.Lexical.Basic

namespace Spec.Lexical

def scalar_value (c : Nat) : Bool := c ≤ 0x10FFFF && !(0xD800 ≤ c && c ≤ 0xDFFF)

def utf8 (c : Nat) : List Nat :=
  if c < 0x80 then [c]
  else if c < 0x800 then [0xC0 + c / 0x40, 0x80 + c % 0x40]
  else if c < 0x10000 then [0xE0 + c / 0x1000, 0x80 + c / 0x40 % 0x40, 0x80 + c % 0x40]
  else [0xF0 + c / 0x40000, 0x80 + c / 0x1000 % 0x40, 0x80 + c / 0x40 % 0x40, 0x80 + c % 0x40]

def payload : List Nat → Nat
  | [a] => a
  | [a, b] => a % 0x20 * 0x40 + b % 0x40
  | [a, b, c] => a % 0x10 * 0x1000 + b % 0x40 * 0x40 + c % 0x40
  | [a, b, c, d] => a % 0x08 * 0x40000 + b % 0x40 * 0x1000 + c % 0x40 * 0x40 + d % 0x40
  | _ => 0

def decode (w : List Nat) : Option (Nat × Nat) :=
  [1, 2, 3, 4].findSome? fun width =>
    let c := payload (w.take width)
    if scalar_value c && utf8 c == w.take width then some (c, width) else none

def characters (w : List Nat) : List (Nat × Nat) := go w.length w
where
  go : Nat → List Nat → List (Nat × Nat)
    | 0, _ => []
    | fuel + 1, w =>
      match decode w with
      | some (c, width) => (c, width) :: go fuel (w.drop width)
      | none => []

def utf8_text (text : String) : List Nat := text.toList.flatMap fun ch => utf8 ch.toNat

end Spec.Lexical
