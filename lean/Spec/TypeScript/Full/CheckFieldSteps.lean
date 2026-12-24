import Spec.TypeScript.Full.CheckField
import Spec.TypeScript.Full.CheckModifierSteps

namespace Spec.TypeScript.Full.Fields

abbrev Answer := Option (Alternative .field_check × Span)

def initialized (env : CheckEnv) (n : Node) (owner : Kind) : Answer :=
  ((n.atRole "initializer").bind (operandSpan env)).bind fun span =>
    if owner == .interfaceDeclaration then some (⟨"interface_initializer", by decide⟩, span)
    else if owner == .typeLiteral then some (⟨"type_initializer", by decide⟩, span) else none

def settled (n : Node) : Bool :=
  n.flags.ambient || (n.hasModifier .staticKeyword || n.hasModifier .abstractKeyword)

def definite (n : Node) (owner : Kind) : Answer :=
  (n.atRole "exclamationToken").bind fun bang =>
    if n.hasRole "initializer" then some (⟨"definite_initializer", by decide⟩, bang.span)
    else if n.hasRole "type" then
      if !owner.classLike || settled n then some (⟨"definite_context", by decide⟩, bang.span)
      else none
    else some (⟨"definite_type", by decide⟩, bang.span)

def constructorName (src : Source) (name : Node) : Bool :=
  name.kind == .stringLiteral && name.propertyKey src == some (Initial.ascii "constructor")

def member (src : Source) (n name : Node) (owner : Kind) : Answer :=
  if owner.classLike then
    if constructorName src name then some (⟨"constructor_name", by decide⟩, name.span)
    else if n.hasModifier .accessorKeyword then
      (n.atRole "questionToken").map fun q => (⟨"optional_accessor", by decide⟩, q.span)
    else none
  else none

def declared (env : CheckEnv) (n name : Node) (owner : Kind) : Answer :=
  match member env.src n name owner with
  | some issue => some issue
  | none => definite n owner

def field (k : Kind) : Bool := k == .propertyDeclaration || k == .propertySignature

def steps (env : CheckEnv) (n : Node) (path : List Ancestor) : Answer :=
  if field n.kind then
    (path.head?.map Ancestor.parent).bind fun owner => (n.atRole "name").bind fun name =>
      if name.mappedPropertyName then none
      else if n.kind == .propertySignature then initialized env n owner.kind
      else declared env n name owner.kind
  else none

private def signature (env : CheckEnv) (n : Node) (owner : Kind) : Answer := do
  let span ← operandSpan env (← n.atRole "initializer")
  if owner == .interfaceDeclaration then
    return (⟨"interface_initializer", by decide⟩, span)
  guard (owner == .typeLiteral)
  return (⟨"type_initializer", by decide⟩, span)

private theorem signature_eq (env : CheckEnv) (n : Node) (owner : Kind) :
    signature env n owner = initialized env n owner := by
  rw [signature, initialized]
  cases n.atRole "initializer" with
  | none => rfl
  | some value =>
    dsimp only [Option.bind_eq_bind, Option.bind_some]
    cases operandSpan env value with
    | none => rfl
    | some span =>
      dsimp only [Option.bind_eq_bind, Option.bind_some]
      cases owner == .interfaceDeclaration <;> cases owner == .typeLiteral <;> rfl

private def last (n : Node) (owner : Kind) : Answer := do
  let bang ← n.atRole "exclamationToken"
  if n.hasRole "initializer" then return (⟨"definite_initializer", by decide⟩, bang.span)
  if !(n.hasRole "type") then return (⟨"definite_type", by decide⟩, bang.span)
  guard (!owner.classLike || n.flags.ambient || n.hasModifier .staticKeyword ||
    n.hasModifier .abstractKeyword)
  return (⟨"definite_context", by decide⟩, bang.span)

private theorem last_eq (n : Node) (owner : Kind) : last n owner = definite n owner := by
  rw [last, definite, settled]
  cases n.atRole "exclamationToken" with
  | none => rfl
  | some bang =>
    cases n.hasRole "initializer" <;> cases n.hasRole "type" <;> cases owner.classLike <;>
      cases n.flags.ambient <;> cases n.hasModifier .staticKeyword <;>
      cases n.hasModifier .abstractKeyword <;> rfl

private def property (env : CheckEnv) (n name : Node) (owner : Kind) : Answer := do
  if owner.classLike then
    if name.kind == .stringLiteral &&
        name.propertyKey env.src == some (Initial.ascii "constructor") then
      return (⟨"constructor_name", by decide⟩, name.span)
    if n.hasModifier .accessorKeyword then
      if let some q := n.atRole "questionToken" then
        return (⟨"optional_accessor", by decide⟩, q.span)
  last n owner

private theorem property_eq (env : CheckEnv) (n name : Node) (owner : Kind) :
    property env n name owner = declared env n name owner := by
  rw [property, last_eq, declared, member, ← constructorName]
  cases owner.classLike with
  | false => rfl
  | true =>
    cases constructorName env.src name with
    | true => rfl
    | false =>
      cases n.hasModifier .accessorKeyword with
      | false => rfl
      | true => cases n.atRole "questionToken" <;> rfl

theorem steps_eq (env : CheckEnv) (n : Node) (path : List Ancestor) :
    fieldProblem env ⟨n, path⟩ = steps env n path := by
  have shape : fieldProblem env ⟨n, path⟩ = (do
      guard (field n.kind)
      let a ← path.head?
      let name ← n.atRole "name"
      guard (!name.mappedPropertyName)
      if n.kind == .propertySignature then signature env n a.parent.kind
      else property env n name a.parent.kind) := rfl
  rw [shape, steps]
  cases field n.kind with
  | false => rfl
  | true =>
    cases path with
    | nil => rfl
    | cons a outer =>
      cases n.atRole "name" with
      | none => rfl
      | some name =>
        dsimp only [Option.bind_eq_bind, List.head?_cons, Option.map_some, Option.bind_some]
        rw [signature_eq, property_eq]
        cases name.mappedPropertyName <;> rfl

def separate (n : Node) : Option Span :=
  if n.kind == .propertyDeclaration then
    (n.atRole "name").bind fun name =>
      if n.hasRole "initializer" then
        if n.hasModifier .abstractKeyword then some name.span else none
      else none
  else none

theorem separate_eq (env : CheckEnv) (n : Node) (path : List Ancestor) :
    abstractInitializer env ⟨n, path⟩ = separate n := by
  rw [abstractInitializer, separate]
  cases n.kind == .propertyDeclaration <;> cases n.hasModifier .abstractKeyword <;>
    cases n.hasRole "initializer" <;> cases n.atRole "name" <;> rfl

end Spec.TypeScript.Full.Fields
