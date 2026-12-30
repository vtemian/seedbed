import Spec.CSS.Token

namespace Spec.CSS

def prefixedToken (src : Source) (p : Nat) : Option Token :=
  let first := peek src p
  if first.value = 35 then
    let stop := runEnd src first.next .name
    if first.next < stop then
      let kind := if startsIdentifier src first.next then Kind.idHash else Kind.hash
      some ⟨kind, p, stop⟩
    else none
  else if first.value = 64 then
    if startsIdentifier src first.next then some ⟨.atKeyword, p, runEnd src first.next .name⟩
    else none
  else none

example : prefixedToken [35, 49, 50] 0 = some ⟨.hash, 0, 3⟩ := by decide +kernel
example : prefixedToken [35, 45, 50] 0 = some ⟨.hash, 0, 3⟩ := by decide +kernel
example : prefixedToken [35, 92, 51, 49, 32, 50] 0 = some ⟨.idHash, 0, 6⟩ := by decide +kernel
example : prefixedToken [64, 45, 50] 0 = none := by decide
example : prefixedToken [64, 45, 45, 40] 0 = some ⟨.atKeyword, 0, 3⟩ := by decide +kernel
example : prefixedToken [35, 92, 13, 10] 0 = none := by decide +kernel

end Spec.CSS
