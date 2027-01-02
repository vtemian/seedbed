import Spec.CSS.Selector.Name

namespace Spec.CSS.Selector

inductive NTerm where
  | plain | dash | dashDigits
  deriving DecidableEq, Repr

def digitTail (src : Source) (p stop : Nat) : Bool :=
  (decode src p stop).any fun xs => xs.all digit

def nTerm (src : Source) (p stop : Nat) : Option NTerm :=
  if nameMatches src p stop [110] then some .plain
  else do
    let i ← namePrefixEnd src p stop [110, 45]
    let xs ← decode src i stop
    match xs with
    | [] => some .dash
    | c :: cs => if (c :: cs).all digit then some .dashDigits else none

example : nTerm (codes "N") 0 1 = some .plain := by decide +kernel
example : nTerm (codes "n-") 0 2 = some .dash := by decide +kernel
example : nTerm (codes "2n-034") 1 6 = some .dashDigits := by decide +kernel
example : nTerm (codes "N-\\31 2") 0 7 = some .dashDigits := by decide +kernel
example : nTerm (codes "n-\\660") 0 6 = none := by decide +kernel
example : nTerm (codes "N-\\31 2") 0 4 = none := by decide +kernel

end Spec.CSS.Selector
