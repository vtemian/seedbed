import Spec.TypeScript.Full.CheckParameterSteps

namespace Spec.TypeScript.Full.Signatures

abbrev Accessor := ChoiceAnswer .accessor_check

def ending (src : Source) (stop width : Nat) : Option Span :=
  match sourceCharacter src (stop - width) with
  | .scalar _ next => if next == stop then some ⟨stop - width, stop⟩ else none
  | _ => none

def lastScalar (src : Source) (stop : Nat) : List Nat → Option Span
  | [] => none
  | width :: widths =>
    match ending src stop width with
    | some span => some span
    | none => lastScalar src stop widths

private theorem lastScalar_eq (src : Source) (stop : Nat) (ws : List Nat) :
    lastScalar src stop ws = (ws.find? fun w =>
      match sourceCharacter src (stop - w) with
      | .scalar _ next => next == stop
      | _ => false).map fun w => ⟨stop - w, stop⟩ := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [lastScalar, ending, List.find?_cons]
    cases sourceCharacter src (stop - w) with
    | scalar _ next => cases next == stop <;> first | rfl | exact ih
    | eof | error => exact ih

theorem final_eq (src : Source) (n : Node) :
    n.finalCharacter src = lastScalar src n.span.stop [1, 2, 3, 4] := by
  rw [lastScalar_eq]
  simp only [Node.finalCharacter, Option.bind_eq_bind]
  generalize (([1, 2, 3, 4] : List Nat).find? fun w =>
    match sourceCharacter src (n.span.stop - w) with
    | .scalar _ next => next == n.span.stop
    | _ => false) = x
  cases x <;> rfl

def setter (key p : Node) : Accessor := do
  if let some dots := p.atRole "dotDotDotToken" then
    return (⟨"setter_rest", by decide⟩, dots.span)
  if let some q := p.atRole "questionToken" then
    return (⟨"setter_optional", by decide⟩, q.span)
  guard (p.hasRole "initializer")
  return (⟨"setter_default", by decide⟩, key.span)

def endSetter (n key p : Node) : Accessor :=
  if n.hasRole "type" then some (⟨"setter_return", by decide⟩, key.span)
  else setter key p

def isThis (src : Source) (p : Node) : Bool :=
  (p.atRole "name").any (·.identifierIs src "this")

def arity (src : Source) (n key : Node) (getter : Bool) (ps : List Node) : Accessor :=
  if getter then
    match ps with
    | [] => none
    | [p] => if isThis src p then none else some (⟨"getter_arity", by decide⟩, key.span)
    | _ => some (⟨"getter_arity", by decide⟩, key.span)
  else
    match ps with
    | [p] => endSetter n key p
    | [a, p] => if isThis src a then endSetter n key p else
        some (⟨"setter_arity", by decide⟩, key.span)
    | _ => some (⟨"setter_arity", by decide⟩, key.span)

def originalArity (src : Source) (n key : Node) (ps : List Node) : Accessor := do
  let expected := if n.kind == .getAccessor then 0 else 1
  let receiver := ps.length == expected + 1 &&
    ps.head?.any (fun p => (p.atRole "name").any (·.identifierIs src "this"))
  if !receiver && ps.length != expected then
    if n.kind == .getAccessor then return (⟨"getter_arity", by decide⟩, key.span)
    return (⟨"setter_arity", by decide⟩, key.span)
  guard (n.kind == .setAccessor)
  if n.hasRole "type" then return (⟨"setter_return", by decide⟩, key.span)
  let p ← ps.getLast?
  setter key p

theorem arity_eq (src : Source) (n key : Node) (ps : List Node) (ok : n.kind.accessor = true) :
    originalArity src n key ps = arity src n key (n.kind == .getAccessor) ps := by
  have kinds : n.kind = .getAccessor ∨ n.kind = .setAccessor := by
    simpa [Kind.accessor] using ok
  match ps with
  | [] => rcases kinds with k | k <;> rw [originalArity, arity, k] <;> rfl
  | [p] =>
    rcases kinds with k | k <;>
      simp only [originalArity, arity, k, endSetter, isThis, List.head?_cons, Option.any] <;>
      cases p.atRole "name" with
      | none => cases n.hasRole "type" <;> rfl
      | some key =>
        cases key.identifierIs src "this" <;> cases n.hasRole "type" <;> rfl
  | [p, _q] =>
    rcases kinds with k | k <;>
      simp only [originalArity, arity, k, endSetter, isThis, List.head?_cons, Option.any] <;>
      cases p.atRole "name" with
      | none => cases n.hasRole "type" <;> rfl
      | some key =>
        cases key.identifierIs src "this" <;> cases n.hasRole "type" <;> rfl
  | _ :: _ :: _ :: rest =>
    rcases kinds with k | k <;> simp [originalArity, arity, k]

def missing (n : Node) (owner : Kind) (abstractMember body : Bool) : Bool :=
  !n.flags.ambient && !abstractMember && !body &&
    owner != .interfaceDeclaration && owner != .typeLiteral

def shape (src : Source) (n key : Node) (owner : Kind) : Accessor := do
  let abstractMember := n.hasModifier .abstractKeyword
  if missing n owner abstractMember (n.hasRole "body") then
    return (⟨"missing_body", by decide⟩, ← n.finalCharacter src)
  if abstractMember && n.hasRole "body" then
    return (⟨"abstract_body", by decide⟩, key.span)
  if (n.itemsAt "typeParameters").isSome then
    return (⟨"type_parameters", by decide⟩, key.span)
  originalArity src n key (n.childrenAt "parameters")

def member (src : Source) (n : Node) (owner : Kind) : Accessor := do
  let key ← n.atRole "name"
  if owner.classLike && key.identifierIs src "constructor" then
    return (⟨"constructor_name", by decide⟩, key.span)
  shape src n key owner

theorem accessor_eq (env : CheckEnv) (n : Node) (path : List Ancestor) :
    accessorIssue env ⟨n, path⟩ =
      if n.kind.accessor then path.head?.bind fun a => member env.src n a.parent.kind
      else none := by
  simp only [accessorIssue, member, shape, missing, originalArity, setter]
  cases n.kind.accessor <;> cases path <;> rfl

end Spec.TypeScript.Full.Signatures
