import Spec.CSS.Selector.Attribute
import Spec.CSS.Selector.Namespace

namespace Spec.CSS.Selector

inductive Issue where
  | invalidAttribute | unknownNamespace | invalidSelector | invalidPseudo
  deriving DecidableEq, Repr

structure Diagnostic where
  issue : Issue
  token : Token
  deriving DecidableEq, Repr

structure AttrCursor where
  phase : Attribute
  saved : Token
  deriving DecidableEq, Repr

def advanceAttribute (src : Source) (names : List (List Nat)) (a : AttrCursor) (t : Token) :
    Except Diagnostic AttrCursor :=
  let next := attributeStep src a.phase t
  if next = .invalid then .error ⟨.invalidAttribute, t⟩
  else if a.phase = .bar ∧ next = .after ∧
      ¬ namespaceBound src a.saved.start a.saved.stop names then
    .error ⟨.unknownNamespace, a.saved⟩
  else .ok ⟨next, if a.phase = .start ∧ next = .bare then t else a.saved⟩

theorem advanceAttribute_origin (src : Source) (names : List (List Nat)) (a : AttrCursor) (t : Token) :
    match advanceAttribute src names a t with
    | .error d => d.token = a.saved ∨ d.token = t
    | .ok b => b.saved = a.saved ∨ b.saved = t := by
  unfold advanceAttribute
  dsimp only
  grind

theorem advanceAttribute_unknown {src : Source} {names : List (List Nat)} {a : AttrCursor}
    {t bad : Token} :
    advanceAttribute src names a t = .error ⟨.unknownNamespace, bad⟩ ↔
      a.phase = .bar ∧ attributeStep src a.phase t = .after ∧
      ¬ namespaceBound src a.saved.start a.saved.stop names ∧ bad = a.saved := by
  unfold advanceAttribute
  dsimp only
  grind

example : advanceAttribute (codes "x|y") [] ⟨.bar, ⟨.ident, 0, 1⟩⟩ ⟨.ident, 2, 3⟩ =
    .error ⟨.unknownNamespace, ⟨.ident, 0, 1⟩⟩ := by rfl
example : advanceAttribute (codes "x|=") [] ⟨.bar, ⟨.ident, 0, 1⟩⟩ ⟨.delim, 2, 3⟩ =
    .ok ⟨.value, ⟨.ident, 0, 1⟩⟩ := by rfl

end Spec.CSS.Selector
