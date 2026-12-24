import Spec.TypeScript.Lexical.StringEscape

namespace Spec.TypeScript

inductive StringQuote where
  | single | double
  deriving DecidableEq, Repr

def StringQuote.byte : StringQuote → Nat
  | .single => 39
  | .double => 34

def rawStringCharacter (src : Source) (pos : Nat) : StringUnitResult :=
  match sourceCharacter src pos with
  | .error d => .error d
  | .eof => .error ⟨.unterminatedString, pos⟩
  | .scalar value next =>
    if value = 10 ∨ value = 13 then .error ⟨.unterminatedString, pos⟩
    else .ok (some ⟨some value, next, .raw⟩)

def stringCharacter (src : Source) (pos : Nat) (quote : StringQuote) : StringUnitResult :=
  match matchBytes src pos [quote.byte] with
  | some _ => .ok none
  | none =>
    match escapeSequence src pos with
    | .ok none => rawStringCharacter src pos
    | result => result

end Spec.TypeScript
