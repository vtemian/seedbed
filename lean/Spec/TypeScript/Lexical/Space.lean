import Spec.TypeScript.Lexical.Line
import Spec.TypeScript.Lexical.Utf8

namespace Spec.TypeScript

def whiteSpaceCodes : List Nat :=
  [9, 11, 12, 32, 0x85, 0xA0, 0x1680, 0x2000, 0x2001, 0x2002, 0x2003, 0x2004, 0x2005,
   0x2006, 0x2007, 0x2008, 0x2009, 0x200A, 0x200B, 0x202F, 0x205F, 0x3000, 0xFEFF]

def lineTerminatorCodes : List (String × Nat) :=
  [("lf", 10), ("cr", 13), ("ls", 0x2028), ("ps", 0x2029)]

theorem spaces_disjoint :
    whiteSpaceCodes.Nodup ∧ (lineTerminatorCodes.map Prod.snd).Nodup ∧
    ∀ c ∈ whiteSpaceCodes, c ∉ lineTerminatorCodes.map Prod.snd := by decide +kernel

theorem single_terminator_patterns :
    (lineTerminatorCodes.map fun p => (p.1, Lexical.utf8 p.2)) =
      lineTerminators.filter (fun p => p.1 != "crlf") := by decide +kernel

def matchScalar (codes : List Nat) (src : Source) (pos : Nat) : Option Nat :=
  match sourceCharacter src pos with
  | .scalar value next => if value ∈ codes then some next else none
  | .eof | .error _ => none

def whiteSpace (src : Source) (pos : Nat) : Option Nat :=
  matchScalar whiteSpaceCodes src pos

def lineTerminator (src : Source) (pos : Nat) : Option Nat :=
  matchScalar (lineTerminatorCodes.map Prod.snd) src pos

def spaceRun (src : Source) (pos : Nat) : Nat :=
  pos + (((Lexical.characters (src.drop pos)).takeWhile (fun p =>
    decide (p.1 ∈ whiteSpaceCodes))).map Prod.snd).sum

def spaceCursor (src : Source) (pos : Nat) : Nat :=
  match whiteSpace src pos with
  | none => pos
  | some next =>
    if _h : pos < next ∧ next ≤ src.length then spaceCursor src next else pos
termination_by src.length - pos
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le _h.1 _h.2) _h.1

theorem spaceCursor_bounds (src : Source) (pos : Nat) :
    spaceCursor src pos = pos ∨ (pos < spaceCursor src pos ∧ spaceCursor src pos ≤ src.length) := by
  rw [spaceCursor]
  cases whiteSpace src pos with
  | none => exact .inl rfl
  | some stop =>
    dsimp only
    split
    next h =>
      rcases spaceCursor_bounds src stop with he | hb
      · exact .inr (by rw [he]; exact h)
      · exact .inr ⟨Nat.lt_trans h.1 hb.1, hb.2⟩
    · exact .inl rfl
termination_by src.length - pos
decreasing_by
  rename_i h
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le h.1 h.2) h.1

theorem spaceCursor_end (src : Source) : spaceCursor src src.length = src.length :=
  (spaceCursor_bounds src src.length).resolve_right (fun h => Nat.not_lt_of_ge h.2 h.1)

end Spec.TypeScript
