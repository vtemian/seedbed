import Spec.CSS.Selector.Pseudo
import Spec.CSS.Stream

namespace Spec.CSS.Selector

inductive Argument where
  | direction | language | afterLanguage | highlight | done | invalid
  deriving DecidableEq, Repr

def excludedNames : List String :=
  ["default", "initial", "inherit", "unset", "revert", "revert-layer"]

def reservedName (src : Source) (t : Token) : Bool :=
  excludedNames.any fun s => nameMatches src t.start t.stop (codes s)

def argumentStep (src : Source) (a : Argument) (t : Token) : Argument :=
  match t.kind, a with
  | .bom, _ | .comment, _ | .whitespace, _ => a
  | .ident, .direction => .done
  | .ident, .language | .string, .language => .afterLanguage
  | .comma, .afterLanguage => .language
  | .ident, .highlight => if reservedName src t then .invalid else .done
  | _, _ => .invalid

def argumentComplete : Argument → Bool
  | .done | .afterLanguage => true
  | _ => false

theorem reservedName_iff (src : Source) (t : Token) :
    reservedName src t ↔ ∃ s ∈ excludedNames, nameMatches src t.start t.stop (codes s) := by
  simp [reservedName]

theorem invalid_absorbs (src : Source) (t : Token) :
    argumentStep src .invalid t = .invalid := by
  cases t with
  | mk k i j => cases k <;> rfl

example : argumentStep (codes "auto") .direction ⟨.ident, 0, 4⟩ = .done := by decide
example : argumentStep (codes "''") .language ⟨.string, 0, 2⟩ = .afterLanguage := by decide
example : argumentComplete (argumentStep [44] .afterLanguage ⟨.comma, 0, 1⟩) = false := by decide
example : argumentStep (codes "D\\65 fault") .highlight ⟨.ident, 0, 10⟩ = .invalid := by decide +kernel
example : argumentStep (codes "none") .highlight ⟨.ident, 0, 4⟩ = .done := by decide +kernel

end Spec.CSS.Selector
