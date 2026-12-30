import Spec.CSS.Stream

namespace Spec.CSS

inductive Branch where
  | stylesheet | atRule | qualifiedRule | block | declaration | value | important
  | functionValue | parens | brackets | curly | invalid
  deriving DecidableEq, Repr

inductive NodeKind where
  | leaf (kind : Kind)
  | branch (kind : Branch)
  deriving DecidableEq, Repr

structure Row where
  kind : NodeKind
  start : Nat
  stop : Nat
  first : Nat
  deriving DecidableEq, Repr

inductive View where
  | nil
  | add (siblings : View) (kind : NodeKind) (start stop : Nat) (children : View)
  deriving Repr

inductive Means (rows : List Row) : Nat → Nat → View → Prop where
  | empty {i} : Means rows i i .nil
  | snoc {lo i n siblings children} :
      rows[i]? = some n → lo ≤ n.first → n.first ≤ i →
      Means rows lo n.first siblings → Means rows n.first i children →
      Means rows lo (i + 1) (.add siblings n.kind n.start n.stop children)

def Forest (rows : List Row) (lo hi : Nat) : Prop := ∃ v, Means rows lo hi v

def Layout (rows : List Row) (stop : Nat) : Prop :=
  ∀ i n, i < stop → rows[i]? = some n → n.first ≤ i ∧ Forest rows n.first i

def Row.tokens (n : Row) : List Token :=
  match n.kind with
  | .leaf k => [⟨k, n.start, n.stop⟩]
  | .branch _ => []

def View.tokens : View → List Token
  | .nil => []
  | .add siblings k a b children =>
    siblings.tokens ++ children.tokens ++ (match k with
      | .leaf t => [⟨t, a, b⟩]
      | .branch _ => [])

def View.rows (lo : Nat) : View → List Row
  | .nil => []
  | .add siblings k a b children =>
    let before := siblings.rows lo
    let first := lo + before.length
    before ++ children.rows first ++ [⟨k, a, b, first⟩]

example : Means [⟨.leaf .eof, 0, 0, 0⟩, ⟨.branch .stylesheet, 0, 0, 0⟩] 0 2
    (.add .nil (.branch .stylesheet) 0 0 (.add .nil (.leaf .eof) 0 0 .nil)) :=
  .snoc (i := 1) (n := ⟨.branch .stylesheet, 0, 0, 0⟩) rfl (by decide) (by decide) .empty
    (.snoc (i := 0) (n := ⟨.leaf .eof, 0, 0, 0⟩) rfl (by decide) (by decide) .empty .empty)

end Spec.CSS
