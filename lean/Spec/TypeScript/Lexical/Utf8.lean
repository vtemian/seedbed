import Spec.Lexical.SourceCharacter
import Spec.TypeScript.Token

namespace Spec.TypeScript

def utf8Sequence (src : Source) (pos : Nat) : Option (Nat × Nat) :=
  Lexical.decode (src.drop pos)

inductive CharacterResult where
  | scalar (value next : Nat)
  | eof
  | error (diagnostic : Diagnostic)
  deriving DecidableEq, Repr

def sourceCharacter (src : Source) (pos : Nat) : CharacterResult :=
  if src.length < pos then .error ⟨.invalidPosition, pos⟩
  else if pos = src.length then .eof
  else
    match utf8Sequence src pos with
    | some (value, width) => .scalar value (pos + width)
    | none => .error ⟨.invalidUtf8, pos⟩

def utf8End (src : Source) (pos : Nat) : Nat :=
  pos + ((Lexical.characters (src.drop pos)).map Prod.snd).sum

def validateUtf8 (src : Source) (pos : Nat) : Option Diagnostic :=
  if src.length < pos then some ⟨.invalidPosition, pos⟩
  else
    let stop := utf8End src pos
    if stop = src.length then none else some ⟨.invalidUtf8, stop⟩

end Spec.TypeScript
