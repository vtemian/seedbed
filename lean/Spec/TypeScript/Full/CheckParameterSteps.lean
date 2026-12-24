import Spec.TypeScript.Full.CheckAccessor
import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.Signatures

def parameterSlot : Kind → Option Nat
  | .functionType | .callSignature | .constructSignature => some 1
  | .constructorType | .«constructor» | .arrowFunction => some 2
  | .getAccessor | .setAccessor => some 3
  | .functionDeclaration | .functionExpression | .methodSignature => some 4
  | .methodDeclaration => some 6
  | _ => none

theorem slot_present (k : Kind) : (parameterSlot k).isSome = k.signature := by
  cases k <;> rfl

theorem slot_layout {k : Kind} {i : Nat} (h : parameterSlot k = some i) :
    k.layout[i]? = some (.many "parameters") := by
  cases k <;> cases h <;> rfl

abbrev Param := ChoiceAnswer .parameter_check

inductive Action
  | stop (issue : Param)
  | more (seen : Bool)

def rest (xs : Initial.Items Node) (p dots key : Node) (later : Bool) : Param := do
  if later then return (⟨"rest_last", by decide⟩, dots.span)
  if let some q := p.atRole "questionToken" then
    return (⟨"rest_optional", by decide⟩, q.span)
  if p.hasRole "initializer" then return (⟨"rest_initializer", by decide⟩, key.span)
  guard (xs.trailingComma && !p.flags.ambient)
  return (⟨"rest_comma", by decide⟩, ⟨xs.span.stop - 1, xs.span.stop⟩)

def ordinary (p key : Node) (seen : Bool) : Action :=
  let marked := (p.atRole "questionToken").isSome
  let init := p.hasRole "initializer"
  if marked && init then
    .stop (some (⟨"optional_initializer", by decide⟩, key.span))
  else if seen && !marked && !init then
    .stop (some (⟨"required_after_optional", by decide⟩, key.span))
  else .more (seen || marked)

def consider (xs : Initial.Items Node) (p : Node) (seen later : Bool) : Action :=
  match p.atRole "name" with
  | none => .stop none
  | some key =>
    match p.atRole "dotDotDotToken" with
    | some dots => .stop (rest xs p dots key later)
    | none => ordinary p key seen

theorem unroll (xs : Initial.Items Node) (seen : Bool) (p : Node) (ps : List Node) :
    parameterListIssue xs seen (p :: ps) =
      match consider xs p seen (!ps.isEmpty) with
      | .stop report => report
      | .more next => parameterListIssue xs next ps := by
  simp only [parameterListIssue, consider, ordinary, Option.bind_eq_bind]
  cases p.atRole "name" with
  | none => rfl
  | some key =>
    cases p.atRole "dotDotDotToken" with
    | some token => rfl
    | none =>
      cases p.atRole "questionToken" <;> cases seen <;> cases p.hasRole "initializer" <;> rfl

def binding (p : Node) (path : List Ancestor) : Param := do
  guard (p.hasRole "initializer" && !(p.hasRole "propertyName"))
  let owner ← bindingOwner path
  guard (owner.kind.signature && !(owner.hasRole "body"))
  return (⟨"bodyless_default", by decide⟩, (← p.atRole "name").span)

def parameter (p : Node) (path : List Ancestor) : Param := do
  let owner := (← path.head?).parent
  guard owner.kind.signature
  if p.hasRole "initializer" then
    guard (!(owner.hasRole "body"))
    return (⟨"bodyless_default", by decide⟩, p.span)
  guard (owner.hasRole "body" && p.hasRole "questionToken")
  guard (← p.atRole "name").kind.bindingPattern
  return (⟨"binding_optional", by decide⟩, p.span)

theorem dispatch (env : CheckEnv) (p : Node) (path : List Ancestor) :
    parameterIssue env ⟨p, path⟩ =
      if (parameterSlot p.kind).isSome then
        (p.itemsAt "parameters").bind fun xs => parameterListIssue xs false xs.values
      else if p.kind == .bindingElement then binding p path
      else if p.kind == .parameter then parameter p path else none := by
  simp only [slot_present, parameterIssue, parameter, binding]
  cases p.kind.signature <;> cases p.kind == .bindingElement <;> cases p.kind == .parameter <;>
    rfl

abbrev Receiver := ChoiceAnswer .receiver_check

def restricted (span : Span) : Kind → Receiver
  | .«constructor» | .constructSignature | .constructorType =>
    some (⟨"constructor", by decide⟩, span)
  | .arrowFunction => some (⟨"arrow", by decide⟩, span)
  | .getAccessor | .setAccessor => some (⟨"accessor", by decide⟩, span)
  | _ => none

def receiver (p : Node) (path : List Ancestor) : Receiver := do
  let owner := (← path.head?).parent
  guard owner.kind.signature
  if (← owner.atRole "parameters").span != p.span then
    return (⟨"placement", by decide⟩, p.span)
  restricted p.span owner.kind

theorem receiver_eq (env : CheckEnv) (p : Node) (path : List Ancestor) :
    receiverIssue env ⟨p, path⟩ =
      if p.receiver env.src then receiver p path else none := by
  simp only [receiverIssue, receiver, restricted]
  cases p.receiver env.src <;> rfl

end Spec.TypeScript.Full.Signatures
