import Spec.Actions

namespace Spec

def interpolationText (toks : List Tok) (op delimiter : Nat) : Span :=
  ⟨(tokSpan toks op).stop, (tokSpan toks delimiter).start⟩

structure InterpolationBoundary (src : List Nat) (toks : List Tok) (op delimiter : Nat)
    (debug : Bool) : Prop where
  brace : kindAt toks op = some .Lbrace
  afterOpen : op < delimiter
  inBounds : delimiter < toks.length
  isDebug : kindAt toks delimiter = some .Equal ↔ debug = true
  rhs : ∃ v fuel, ∀ n, fuel ≤ n → parseRule pythonGrammar src toks n .annotated_rhs (op + 1) =
    some (.matched (.node v) delimiter)

end Spec
