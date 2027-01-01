import Spec.CSS.Body

namespace Spec.CSS

def eofRow (size i : Nat) : Row := ⟨.leaf .eof, size, size, i⟩

def rootRow (size : Nat) : Row := ⟨.branch .stylesheet, 0, size, 0⟩

def File (rows : List Row) (size : Nat) : Prop :=
  ∃ i, rows.length = i + 2 ∧ BodyPrefix rows size i ∧ boundary rows i = size ∧
    rows[i]? = some (eofRow size i) ∧ rows[i + 1]? = some (rootRow size)

def stylesheet (size : Nat) (body : View) : View :=
  .add .nil (.branch .stylesheet) 0 size (.add body (.leaf .eof) size size .nil)

example : File [eofRow 0 0, rootRow 0] 0 := ⟨0, rfl, .empty _ _, rfl, rfl, rfl⟩

example : ¬File [eofRow 1 0, rootRow 1] 1 := by
  rintro ⟨i, len, _, stop, _⟩
  have : i = 0 := Nat.add_right_cancel (show i + 2 = 0 + 2 from len.symm)
  subst i
  exact Nat.zero_ne_one stop

end Spec.CSS
