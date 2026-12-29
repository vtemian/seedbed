import Spec.CSS.Token

namespace Spec.CSS

def markerToken (src : Source) (p : Nat) : Option Token :=
  let a := peek src p
  if a.value = 0xFEFF then
    if p = 0 then some ⟨.bom, p, a.next⟩ else none
  else if a.value = 60 then
    let b := peek src a.next
    let c := peek src b.next
    let d := peek src c.next
    if b.value == 33 && c.value == 45 && d.value == 45 then some ⟨.cdo, p, d.next⟩
    else none
  else if a.value = 45 then
    let b := peek src a.next
    let c := peek src b.next
    if b.value == 45 && c.value == 62 then some ⟨.cdc, p, c.next⟩
    else none
  else none

example : markerToken [0xEF, 0xBB, 0xBF, 32] 0 = some ⟨.bom, 0, 3⟩ := by decide
example : markerToken [32, 0xEF, 0xBB, 0xBF] 1 = none := by decide
example : markerToken [0xEF, 0xBB] 0 = none := by decide
example : markerToken [60, 33, 45, 45] 0 = some ⟨.cdo, 0, 4⟩ := by decide
example : markerToken [60, 33, 45] 0 = none := by decide
example : markerToken [32, 45, 45, 62] 1 = some ⟨.cdc, 1, 4⟩ := by decide
example : markerToken [45, 45, 45, 62] 0 = none := by decide

end Spec.CSS
