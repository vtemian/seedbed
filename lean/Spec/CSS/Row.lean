import Spec.CSS.Forest

namespace Spec.CSS

def boundary (rows : List Row) : Nat → Nat
  | 0 => 0
  | i + 1 => (rows[i]?.map Row.stop).getD 0

def Row.Shape (n : Row) (i cursor : Nat) : Prop :=
  match n.kind with
  | .leaf k => k ≠ .eof ∧ n.first = i ∧ n.start < n.stop
  | .branch k =>
    k ≠ .stylesheet ∧ n.stop = cursor ∧
      (if n.first = i then k = .value ∧ 0 < n.start else n.start < n.stop)

def BodyRow (rows : List Row) (size i : Nat) (n : Row) : Prop :=
  n.first ≤ i ∧ n.stop ≤ size ∧ n.start = boundary rows n.first ∧ n.Shape i (boundary rows i)

def ValidBodyRow (rows : List Row) (size i : Nat) : Prop :=
  ∃ n, rows[i]? = some n ∧ BodyRow rows size i n

example : ValidBodyRow [⟨.leaf .colon, 0, 1, 0⟩, ⟨.branch .value, 1, 1, 1⟩] 1 1 :=
  ⟨⟨.branch .value, 1, 1, 1⟩, rfl, by unfold BodyRow Row.Shape; decide⟩

example : ¬ValidBodyRow [⟨.leaf .eof, 0, 0, 0⟩] 0 0 := by
  simp [ValidBodyRow, BodyRow, Row.Shape]

end Spec.CSS
