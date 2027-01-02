import Spec.CSS.Number
import Spec.CSS.Selector.NTerm

namespace Spec.CSS.Selector

inductive AnbToken where
  | skip | space | plus | minus | unsigned | signed | parity | filter
  | bare (term : NTerm)
  | scaled (term : NTerm)
  | other
  deriving DecidableEq, Repr

def anbTerm (src : Source) (p stop : Nat) (bare : Bool) : AnbToken :=
  match nTerm src p stop with
  | some term => if bare then .bare term else .scaled term
  | none => .other

def anbName (src : Source) (p stop : Nat) : AnbToken :=
  if nameMatches src p stop (codes "odd") || nameMatches src p stop (codes "even") then .parity
  else if nameMatches src p stop (codes "of") then .filter
  else
    match namePrefixEnd src p stop [45] with
    | none => anbTerm src p stop true
    | some i => anbTerm src i stop false

def anbNumber (src : Source) (p stop : Nat) (dimension : Bool) : AnbToken :=
  let i := afterSign src p
  let j := runEnd src i .digits
  if i < j then
    if dimension then anbTerm src j stop false
    else if j = stop then (if i = p then .unsigned else .signed) else .other
  else .other

def anbToken (src : Source) (t : Token) : AnbToken :=
  match t.kind with
  | .bom | .comment => .skip
  | .whitespace => .space
  | .ident => anbName src t.start t.stop
  | .number => anbNumber src t.start t.stop false
  | .dimension => anbNumber src t.start t.stop true
  | .delim =>
    let c := (peek src t.start).value
    if c = 43 then .plus else if c = 45 then .minus else .other
  | _ => .other

example : anbName (codes "n-") 0 2 = .bare .dash := by decide +kernel
example : anbName (codes "-N-2") 0 4 = .scaled .dashDigits := by decide +kernel
example : anbNumber (codes "+2n") 0 3 true = .scaled .plain := by decide +kernel
example : anbNumber (codes "2e0n") 0 4 true = .other := by decide +kernel
example : anbNumber (codes "+0") 0 2 false = .signed := by decide +kernel

end Spec.CSS.Selector
