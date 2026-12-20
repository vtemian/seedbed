import Proofs.TypeScript.Lexical.Line
import Proofs.TypeScript.Lexical.Token
import Spec.TypeScript.Lexical.Punctuator
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.punctuator

open Spec.TypeScript

abbrev Entry := token.TokenKind × U8 × U8 × U8

def tailBytes (a b c : U8) : List Nat :=
  if a = 0#u8 then [] else
    a.val :: (if b = 0#u8 then [] else b.val :: (if c = 0#u8 then [] else [c.val]))

def specEntry (e : Entry) : PunctuatorEntry :=
  (specTokenKind e.1, tailBytes e.2.1 e.2.2.1 e.2.2.2)

@[step]
theorem tails_spec (first : U8) :
    punctuators.tails first ⦃ r => r.val.map specEntry = punctuatorTails first.val ⦄ := by
  unfold punctuators.tails
  split <;> simp only [WP.spec_ok, Array.val_to_slice] <;> try with_unfolding_all rfl
  simp only [u8_eq_iff] at *
  unfold punctuatorTails
  split <;> first | contradiction | with_unfolding_all rfl

end seedbed_typescript.scanner.punctuator
