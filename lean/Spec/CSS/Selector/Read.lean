import Spec.CSS.Selector.AttributeCheck
import Spec.CSS.Selector.Subject

namespace Spec.CSS.Selector

structure PseudoContext where
  subject : Subject
  realOnly : Bool
  insideHas : Bool
  deriving DecidableEq, Repr

def tokenRole (src : Source) (t : Token) (double : Bool) : Option Pseudo :=
  if t.kind = .ident then
    if double && (namePrefixEnd src t.start t.stop (codes "-webkit-")).isSome then some .element
    else pseudoRole src t.start t.stop
  else if t.kind = .function ∧ t.start < t.stop then pseudoRole src t.start (t.stop - 1)
  else none

def readPseudo (src : Source) (t : Token) (double : Bool) (c : PseudoContext) :
    Except Diagnostic (Pseudo × Subject) :=
  let bad : Except Diagnostic (Pseudo × Subject) := .error ⟨.invalidPseudo, t⟩
  match tokenRole src t double with
  | none => bad
  | some role =>
    if c.insideHas ∧ role = .relational then bad
    else
      match pseudoStep c.subject role double (t.kind == .function) c.realOnly with
      | none => bad
      | some subject => .ok (role, subject)

theorem readPseudo_nested {src : Source} {t : Token} {double : Bool} {c : PseudoContext}
    (inside : c.insideHas) (role : tokenRole src t double = some .relational) :
    readPseudo src t double c = .error ⟨.invalidPseudo, t⟩ := by
  simp [readPseudo, inside, role]

theorem readPseudo_error {src : Source} {t : Token} {double : Bool} {c : PseudoContext}
    {d : Diagnostic} (h : readPseudo src t double c = .error d) : d = ⟨.invalidPseudo, t⟩ := by
  unfold readPseudo at h
  dsimp only at h
  grind

example : tokenRole (codes "-WEBKIT-x") ⟨.ident, 0, 9⟩ true = some .element := by decide +kernel
example : tokenRole (codes "-WEBKIT-x(") ⟨.function, 0, 10⟩ true = none := by decide +kernel
example : tokenRole (codes "Has(") ⟨.function, 0, 4⟩ false = some .relational := by decide +kernel

end Spec.CSS.Selector
