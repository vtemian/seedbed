import Spec.CSS.Comment
import Spec.CSS.Ident
import Spec.CSS.Marker
import Spec.CSS.Number
import Spec.CSS.Prefixed

namespace Spec.CSS

def specialToken (src : Source) (p c : Nat) : Option Token :=
  if c = 47 then commentToken src p
  else if isQuote c then stringToken src p
  else if c == 35 || c == 64 then prefixedToken src p
  else if c == 45 || c == 60 || c == 0xFEFF then markerToken src p
  else none

def numericLead (c : Nat) : Bool := c == 43 || c == 45 || c == 46 || digit c

def scan (src : Source) (p : Nat) : Token :=
  let c := (peek src p).value
  match specialToken src p c with
  | some t => t
  | none =>
    match (if numericLead c then numericToken src p else none) with
    | some t => t
    | none => (identLike src p).getD (fallbackToken src p)

abbrev Tokenization (src : Source) (ts : List Token) : Prop :=
  Trace src.length (scan src) 0 ts

example : scan [45, 45, 62] 0 = ⟨.cdc, 0, 3⟩ := by decide +kernel
example : scan [45, 45, 45, 62] 0 = ⟨.ident, 0, 3⟩ := by decide +kernel
example : scan [45, 46, 53, 101, 109] 0 = ⟨.dimension, 0, 5⟩ := by decide +kernel
example : scan [0xEF, 0xBB, 0xBF, 97] 0 = ⟨.bom, 0, 3⟩ := by decide +kernel
example : scan [32, 0xEF, 0xBB, 0xBF, 97] 1 = ⟨.ident, 1, 5⟩ := by decide +kernel
example : scan [64, 49] 0 = ⟨.delim, 0, 1⟩ := by decide +kernel
example : scan [35, 49] 0 = ⟨.hash, 0, 2⟩ := by decide +kernel
example : scan [255] 1 = eof 1 := by decide +kernel

end Spec.CSS
