import Spec.CSS.Selector.AttributeCheck
import Spec.CSS.Selector.Position

namespace Spec.CSS.Selector

structure SelectorCursor where
  phase : Position
  saved : Token
  deriving DecidableEq, Repr

def advanceSelector (src : Source) (names : List (List Nat)) (c : SelectorCursor) (t : Token) :
    Except Diagnostic SelectorCursor :=
  let next := selectorStep src c.phase t
  if next = .invalid then .error ⟨.invalidSelector, t⟩
  else if c.phase = .namedBar ∧ next = .compound ∧
      ¬ namespaceBound src c.saved.start c.saved.stop names then
    .error ⟨.unknownNamespace, c.saved⟩
  else .ok ⟨next, if next = .typeName ∧ c.phase ≠ .typeName then t else c.saved⟩

theorem advanceSelector_origin (src : Source) (names : List (List Nat)) (c : SelectorCursor) (t : Token) :
    match advanceSelector src names c t with
    | .error d => d.token = c.saved ∨ d.token = t
    | .ok b => b.saved = c.saved ∨ b.saved = t := by
  unfold advanceSelector
  dsimp only
  grind

theorem advanceSelector_unknown {src : Source} {names : List (List Nat)} {c : SelectorCursor}
    {t bad : Token} :
    advanceSelector src names c t = .error ⟨.unknownNamespace, bad⟩ ↔
      c.phase = .namedBar ∧ selectorStep src c.phase t = .compound ∧
      ¬ namespaceBound src c.saved.start c.saved.stop names ∧ bad = c.saved := by
  unfold advanceSelector
  dsimp only
  grind

example : advanceSelector (codes "x|*") [] ⟨.namedBar, ⟨.ident, 0, 1⟩⟩ ⟨.delim, 2, 3⟩ =
    .error ⟨.unknownNamespace, ⟨.ident, 0, 1⟩⟩ := by rfl
example : advanceSelector (codes "x||") [] ⟨.namedBar, ⟨.ident, 0, 1⟩⟩ ⟨.delim, 2, 3⟩ =
    .ok ⟨.start, ⟨.ident, 0, 1⟩⟩ := by rfl
example : advanceSelector (codes "x|y") [[120]] ⟨.namedBar, ⟨.ident, 0, 1⟩⟩ ⟨.ident, 2, 3⟩ =
    .ok ⟨.compound, ⟨.ident, 0, 1⟩⟩ := by
  have h : namespaceBound (codes "x|y") 0 1 [[120]] := by decide +kernel
  simp only [advanceSelector, h]
  rfl

end Spec.CSS.Selector
