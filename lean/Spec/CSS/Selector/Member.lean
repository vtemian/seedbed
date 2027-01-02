import Spec.CSS.Priority
import Spec.CSS.Selector.Read
import Spec.CSS.Selector.TypeCheck

namespace Spec.CSS.Selector

structure Member where
  cursor : SelectorCursor
  context : PseudoContext
  deriving DecidableEq, Repr

def afterColon (p : Position) : Bool := p == .colon || p == .doubleColon

def ampersand (src : Source) (t : Token) : Bool :=
  t.kind == .delim && (peek src t.start).value == 38

def memberAllows (src : Source) (m : Member) (t : Token) (nesting : Bool) : Bool :=
  let p := m.cursor.phase
  if m.context.subject = .real then nesting || !ampersand src t
  else trivia t.kind || afterColon p || (p != .gap && t.kind == .colon)

def advanceMember (src : Source) (names : List (List Nat)) (m : Member) (t : Token) (nesting : Bool) :
    Except Diagnostic (Member × Option Pseudo) :=
  match advanceSelector src names m.cursor t with
  | .error d => .error d
  | .ok c =>
    if memberAllows src m t nesting then
      if afterColon m.cursor.phase && c.phase == .compound then
        match readPseudo src t (m.cursor.phase == .doubleColon) m.context with
        | .error d => .error d
        | .ok (role, s) => .ok (⟨c, {m.context with subject := s}⟩, some role)
      else .ok (⟨c, m.context⟩, none)
    else .error ⟨.invalidSelector, t⟩

theorem advanceMember_origin (src : Source) (names : List (List Nat)) (m : Member) (t : Token)
    (nesting : Bool) :
    match advanceMember src names m t nesting with
    | .error d => d.token = m.cursor.saved ∨ d.token = t
    | .ok (b, _) => b.cursor.saved = m.cursor.saved ∨ b.cursor.saved = t := by
  have origin := advanceSelector_origin src names m.cursor t
  unfold advanceMember
  cases h : advanceSelector src names m.cursor t with
  | error d => rw [h] at origin; exact origin
  | ok c =>
    rw [h] at origin
    by_cases allowed : memberAllows src m t nesting
    · simp only [allowed, ↓reduceIte]
      by_cases named : afterColon m.cursor.phase && c.phase == .compound
      · simp only [named, ↓reduceIte]
        cases bad : readPseudo src t (m.cursor.phase == .doubleColon) m.context with
        | error d => rw [readPseudo_error bad]; exact Or.inr rfl
        | ok pair => cases pair; exact origin
      · simp only [named]; exact origin
    · simp [allowed]

example : afterColon .doubleColon := by decide
example : ampersand [38] ⟨.delim, 0, 1⟩ := by decide +kernel
example : ampersand [92, 38] ⟨.ident, 0, 2⟩ = false := by decide +kernel

end Spec.CSS.Selector
