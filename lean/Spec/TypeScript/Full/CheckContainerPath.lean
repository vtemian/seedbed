import Spec.TypeScript.Full.CheckStrict

namespace Spec.TypeScript.Full.ContainerPath

def containerKind (k : Kind) : Bool :=
  k.jumpBoundary || [Kind.moduleDeclaration, .propertyDeclaration, .propertySignature,
    .methodSignature, .callSignature, .constructSignature, .indexSignature, .enumDeclaration].contains k

def selected (arrows : Bool) (k : Kind) : Bool :=
  containerKind k && (arrows || k != .arrowFunction)

def decoratorSkip (p m : Kind) : Nat :=
  if p == .parameter && m.callable then 2 else if containerKind p then 1 else 0

def offset : Kind → List Ancestor → Nat
  | .computedPropertyName, _ => 2
  | .decorator, p :: m :: _ => decoratorSkip p.parent.kind m.parent.kind
  | _, _ => 0

theorem seek (arrows : Bool) (a : Ancestor) (path : List Ancestor) :
    nearestContainer arrows 0 (a :: path) =
      if selected arrows a.parent.kind then some a.parent.kind
      else nearestContainer arrows (offset a.parent.kind path) path := by
  rw [nearestContainer]

theorem skip (arrows : Bool) (i : Nat) (a : Ancestor) (path : List Ancestor) :
    nearestContainer arrows (i + 1) (a :: path) = nearestContainer arrows i path := by
  rw [nearestContainer]

theorem empty (arrows : Bool) (i : Nat) : nearestContainer arrows i [] = none := by
  rw [nearestContainer]

def named (k : Kind) : Bool := k == .functionDeclaration || k == .classDeclaration

def start : List Ancestor → Nat
  | [] => 0
  | a :: _ => if a.role == "name" && named a.parent.kind then 1 else 0

theorem top (n : Node) (path : List Ancestor) :
    (Visit.mk n path).topLevel =
      (nearestContainer true 0 (path.drop (start path))).isNone := by
  cases path with
  | nil => rfl
  | cons a rest =>
    rw [Visit.topLevel, start, named]
    cases a.role == "name" && (a.parent.kind == .functionDeclaration ||
      a.parent.kind == .classDeclaration) <;> rfl

end Spec.TypeScript.Full.ContainerPath
