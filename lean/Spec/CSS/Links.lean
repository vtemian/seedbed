import Spec.CSS.Components

namespace Spec.CSS

def componentEnd (ends : List Nat) (i : Nat) : Nat := ends.getD i ends.length

def closes (opener next : Kind) : Prop := closeFor opener = some next

example : componentEnd [4, 3, 3, 4] 1 = 3 := by decide
example : componentEnd [4, 3, 3, 4] 9 = 4 := by decide

end Spec.CSS
