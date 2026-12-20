import Spec.TypeScript.Traversal

namespace Spec.TypeScript.Initial

inductive Violation where
  | duplicateJsxAttribute (offset : Nat)
  deriving DecidableEq, Repr

def earlier : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

theorem earlier_none (a : Option Nat) : earlier a none = a := by
  cases a <;> rfl

theorem earlier_assoc (a b c : Option Nat) :
    earlier (earlier a b) c = earlier a (earlier b c) := by
  cases a <;> cases b <;> cases c <;> simp [earlier, Nat.min_assoc]

def attributeName (attr : Node) : Option Span :=
  match attr.kind with
  | .jsxAttribute key _ => some key.span
  | _ => none

def sameName (src : Source) (key : Span) (prev : Node) : Bool :=
  match attributeName prev with
  | some p => p.bytes src == key.bytes src
  | none => false

def duplicateAt (src : Source) (prior : List Node) (attr : Node) : Option Nat :=
  match attributeName attr with
  | some key => if prior.any (sameName src key) then some key.start else none
  | none => none

def duplicateAttributes (src : Source) (prior : List Node) : List Node → Option Nat
  | [] => none
  | attr :: rest =>
    earlier (duplicateAt src prior attr) (duplicateAttributes src (prior ++ [attr]) rest)

def checkNode (src : Source) (n : Node) : Option Nat :=
  match n.kind with
  | .jsxAttributes attrs => duplicateAttributes src [] attrs.values
  | _ => none

def checkNodes (src : Source) (nodes : List Node) : Option Nat :=
  nodes.foldr (fun n result => earlier (checkNode src n) result) none

theorem checkNodes_append (src : Source) (xs ys : List Node) :
    checkNodes src (xs ++ ys) = earlier (checkNodes src xs) (checkNodes src ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change earlier _ (checkNodes src (xs ++ ys)) = earlier (earlier _ (checkNodes src xs)) _
    rw [ih, earlier_assoc]

def check (src : Source) (root : Node) : Option Violation :=
  (checkNodes src root.preorder).map Violation.duplicateJsxAttribute

end Spec.TypeScript.Initial
