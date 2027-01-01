import Spec.Rust.Unicode
import Spec.Rust.Utf8

namespace Spec.Rust

def identifierScalar (c : Nat) (first : Bool) : Bool :=
  if first then c == 95 || xidStart c else xidContinue c

def identifierStep (src : Source) (pos : Nat) (first : Bool) : Option Nat :=
  match decodeAt src pos with
  | none => none
  | some (c, width) => if identifierScalar c first then some (pos + width) else none

def xidStep (src : Source) (pos : Nat) (first : Bool) : Option Nat :=
  match decodeAt src pos with
  | none => none
  | some (c, width) =>
    if (if first then xidStart c else xidContinue c) then some (pos + width) else none

def identifierBytes (chars : List (Nat × Nat)) (first : Bool) : Nat :=
  match chars with
  | [] => 0
  | (c, width) :: rest =>
    if identifierScalar c first then
      width + ((rest.takeWhile fun entry => xidContinue entry.1).map Prod.snd).sum
    else 0

def identifierEnd (src : Source) (pos : Nat) (first : Bool) : Nat :=
  pos + identifierBytes (Lexical.characters (src.drop pos)) first

def identifierOrKeywordEnd (src : Source) (pos : Nat) := identifierEnd src pos true

example : identifierOrKeywordEnd (Lexical.utf8_text "λ9a!") 0 = 4 := by decide +kernel
example : identifierOrKeywordEnd (Lexical.utf8_text "_𐐀́ ") 0 = 7 := by decide +kernel
example : identifierOrKeywordEnd [95] 0 = 1 := by decide +kernel
example : identifierOrKeywordEnd [48] 0 = 0 := by decide +kernel
example : identifierOrKeywordEnd [102, 110, 0xC2] 0 = 2 := by decide +kernel

end Spec.Rust
