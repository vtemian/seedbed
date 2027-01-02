import Spec.Rust.Identifier

namespace Spec.Rust

def reservedRawName (name : Source) : Bool :=
  ["_", "crate", "self", "Self", "super"].any fun s => name == Lexical.utf8_text s

def rawIdentifier (src : Source) (pos : Nat) : Except Nat (Option Nat) :=
  if src[pos]? = some 114 ∧ src[pos + 1]? = some 35 then
    let start := pos + 2
    let stop := identifierOrKeywordEnd src start
    if stop = start then .ok none
    else if reservedRawName ((src.drop start).take (stop - start)) then .error stop
    else .ok (some stop)
  else .ok none

example : rawIdentifier (Lexical.utf8_text "r#fn") 0 = .ok (some 4) := by rfl

example : rawIdentifier (Lexical.utf8_text " r#Self!") 1 = .error 7 := by
  have h : identifierOrKeywordEnd (Lexical.utf8_text " r#Self!") 3 = 7 := by decide +kernel
  simp only [rawIdentifier, Nat.reduceAdd, h]
  rfl

example : rawIdentifier (Lexical.utf8_text "r#superπ") 0 = .ok (some 9) := by rfl

example : rawIdentifier (Lexical.utf8_text "r#\"x\"#") 0 = .ok none := by
  have h : identifierOrKeywordEnd (Lexical.utf8_text "r#\"x\"#") 2 = 2 := by decide +kernel
  simp [rawIdentifier, h]

end Spec.Rust
