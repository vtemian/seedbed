import Spec.CSS.Parse

namespace Spec.CSS

def Checked (src : Source) : Option (List Row) → Prop
  | some rows => Exact src rows ∧ File rows src.length
  | none => ∃ rows, Exact src rows ∧ ¬File rows src.length

example : Checked [] (some [eofRow 0 0, rootRow 0]) :=
  ⟨⟨[eof 0], [], .done, .stop .done, rfl⟩,
    ⟨0, rfl, .empty _ _, rfl, rfl, rfl⟩⟩

end Spec.CSS
