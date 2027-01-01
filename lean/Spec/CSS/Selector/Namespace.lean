import Spec.CSS.Selector.Name

namespace Spec.CSS.Selector

def sameName (src : Source) (p stop : Nat) (word : List Nat) : Bool :=
  decide (decode src p stop = some word)

def namespaceBound (src : Source) (p stop : Nat) (names : List (List Nat)) : Bool :=
  decide (p < stop) && names.any (sameName src p stop)

theorem namespaceBound_iff {src : Source} {p stop : Nat} {names : List (List Nat)} :
    namespaceBound src p stop names ↔
      p < stop ∧ ∃ word ∈ names, decode src p stop = some word := by
  simp [namespaceBound, List.any_eq_true, sameName]

example : namespaceBound (codes "svg") 0 3 [codes "html", codes "svg"] := by decide +kernel
example : namespaceBound (codes "Svg") 0 3 [codes "svg"] = false := by decide +kernel
example : namespaceBound [92, 55, 51, 32, 118, 103, 124] 0 6 [codes "svg"] := by decide +kernel
example : namespaceBound [92, 55, 51, 32, 118, 103, 124] 0 3 [[115]] = false := by decide +kernel
example : namespaceBound [255] 0 1 [[65533]] := by decide +kernel
example : namespaceBound [] 0 0 [[]] = false := by decide +kernel

end Spec.CSS.Selector
