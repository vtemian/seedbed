import SeedbedPython.Funs

namespace Spec.Check

open seedbed_python.check

def unicodeWord (row column : Nat) : Nat :=
  match unicode.PAGES.val[row]? with
  | none => 0
  | some page =>
    match page.val[column]? with
    | none => 0
    | some word => word.val

def unicodeValue (word : Nat) : Nat := word - 33554432 * (word / 33554432)

theorem unicodeValue_mod (word : Nat) : unicodeValue word = word % 33554432 :=
  Nat.mod_eq_sub_mul_div.symm

def unicodeEdge (index : Nat) : Nat :=
  if index ≥ 81920 then 0
  else unicodeValue (unicodeWord (index / 640) (index / 5 % 128) / 2 ^ (index % 5 * 25))

def unicodeMove (state letter : Nat) : Nat :=
  if state ≥ 81920 then 0
  else
    let key := if 97 ≤ letter ∧ letter ≤ 122 then letter - 32 else letter
    let edge := unicodeEdge (state + key)
    if edge % 256 = key then edge / 256 else 0

def unicodeTail (src : List Nat) : Nat → Nat → Nat → Bool
  | 0, _, state => state < unicode.FIRST_NONFINAL.val
  | remaining + 1, pos, state =>
    let next := unicodeMove state (src.getD pos 0)
    if next = 0 then false else unicodeTail src remaining (pos + 1) next

def unicodeName (src : List Nat) (start stop : Nat) : Bool :=
  unicodeTail src (stop - start) start unicode.ROOT.val

end Spec.Check
