import Spec.Lexical.SourceCharacter

namespace Spec.CSS

abbrev Source := List Nat

structure Scalar where
  value : Nat
  next : Nat
  deriving DecidableEq, Repr

def normalize (c : Nat) : Nat :=
  if c = 0 then 0xFFFD else if c = 12 ∨ c = 13 then 10 else c

def readScalar (src : Source) (p : Nat) : Option Scalar :=
  if p < src.length then
    if src[p]? = some 13 ∧ src[p + 1]? = some 10 then some ⟨10, p + 2⟩
    else match Spec.Lexical.decode (src.drop p) with
      | some (c, width) => some ⟨normalize c, p + width⟩
      | none => some ⟨0xFFFD, p + 1⟩
  else none

def initialBOM (src : Source) : Bool :=
  src.take 3 == [0xEF, 0xBB, 0xBF]

theorem readScalar_none {src : Source} {p : Nat} :
    readScalar src p = none ↔ src.length ≤ p := by
  unfold readScalar
  split
  next h =>
    simp only [Nat.not_le_of_lt h]
    split
    · simp
    · split <;> simp
  next h => simp [Nat.le_of_not_gt h]

example : initialBOM [0xEF, 0xBB, 0xBF, 0] = true := by decide
example : initialBOM [0xEF, 0xBB] = false := by decide
example : readScalar [0, 0xEF, 0xBB, 0xBF] 1 = some ⟨0xFEFF, 4⟩ := by decide
example : readScalar [13, 10, 0] 0 = some ⟨10, 2⟩ := by decide
example : readScalar [13, 12] 0 = some ⟨10, 1⟩ := by decide
example : readScalar [13, 12] 1 = some ⟨10, 2⟩ := by decide
example : readScalar [0] 0 = some ⟨0xFFFD, 1⟩ := by decide
example : readScalar [0] 1 = none := by decide
example : readScalar [0xC0, 0xAF] 0 = some ⟨0xFFFD, 1⟩ := by decide
example : readScalar [0xED, 0xA0, 0x80] 0 = some ⟨0xFFFD, 1⟩ := by decide
example : readScalar [0xF0, 0x9F, 0x8C] 0 = some ⟨0xFFFD, 1⟩ := by decide
example : readScalar [0xF0, 0x9F, 0x8C, 0xB1] 0 = some ⟨0x1F331, 4⟩ := by decide

end Spec.CSS
