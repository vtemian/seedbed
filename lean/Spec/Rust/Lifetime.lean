import Spec.Rust.Raw

namespace Spec.Rust

inductive LifetimeError where
  | unknownPrefix (stop : Nat)
  | reservedRaw (stop : Nat)
  | quotedRaw (stop : Nat)
  deriving DecidableEq, Repr

def rawLifetime (src : Source) (pos : Nat) : Except LifetimeError (Option Nat) :=
  if (src[pos]? = some 39 ∧ src[pos + 1]? = some 114) ∧ src[pos + 2]? = some 35 then
    let start := pos + 3
    let stop := identifierOrKeywordEnd src start
    if stop = start then .error (.unknownPrefix (pos + 2))
    else if src[stop]? = some 39 then .error (.quotedRaw (stop + 1))
    else if reservedRawName ((src.drop start).take (stop - start)) then .error (.reservedRaw stop)
    else .ok (some stop)
  else .ok none

example : rawLifetime (Lexical.utf8_text "'r") 0 = .ok none := by rfl

example : rawLifetime (Lexical.utf8_text "'r#fn") 0 = .ok (some 5) := by rfl

example : rawLifetime (Lexical.utf8_text "'r#9") 0 = .error (.unknownPrefix 2) := by
  have h : identifierOrKeywordEnd (Lexical.utf8_text "'r#9") 3 = 3 := by decide +kernel
  simp only [rawLifetime, Nat.reduceAdd, h]
  rfl

example : rawLifetime (Lexical.utf8_text "'r#_") 0 = .error (.reservedRaw 4) := by rfl

example : rawLifetime (Lexical.utf8_text "'r#_'a") 0 = .error (.quotedRaw 5) := by
  have h : identifierOrKeywordEnd (Lexical.utf8_text "'r#_'a") 3 = 4 := by decide +kernel
  simp only [rawLifetime, Nat.reduceAdd, h]
  rfl

end Spec.Rust
