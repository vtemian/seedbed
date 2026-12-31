import Spec.Rust.Stream

namespace Spec.Rust

def byteIndex (offset : UInt32) : Nat := offset.toNat

def equalBytes (left right : Source) : Bool := left == right

def spells (src : Source) (start stop : Nat) (key : Source) : Bool :=
  decide (start ≤ stop ∧ stop ≤ src.length) &&
    equalBytes ((src.drop start).take (stop - start)) key

theorem spells_token (src : Source) (t : Token) (key : Source) :
    spells src t.start t.stop key = true ↔
      t.start ≤ t.stop ∧ t.stop ≤ src.length ∧ t.bytes src = key := by
  simp [spells, equalBytes, Token.bytes, and_assoc]

theorem spells_length {src key : Source} {start stop : Nat}
    (h : spells src start stop key = true) : start + key.length = stop := by
  simp only [spells, Bool.and_eq_true, decide_eq_true_eq, equalBytes, beq_iff_eq] at h
  obtain ⟨⟨le, bound⟩, rfl⟩ := h
  rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.sub_le_sub_right bound start),
    Nat.add_sub_of_le le]

example : byteIndex 4294967295 = 4294967295 := by decide

example : spells [102, 110, 32, 109, 97, 105, 110] 3 7 [109, 97, 105, 110] = true := by decide

example : spells [102, 110] 0 3 [102, 110] = false := by decide

example : spells [102, 110] 2 1 [] = false := by decide

example : spells [102, 110] 2 2 [] = true := by decide

end Spec.Rust
