import Spec.TypeScript.Full.CheckTypeContext
import Spec.TypeScript.Full.CheckOperandRun
import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.TypeContext

abbrev Answer := ChoiceAnswer .type_context

inductive Target where
  | mapped | property | infer | other

def target : Kind → Target
  | .mappedType => .mapped
  | .propertyDeclaration | .propertySignature => .property
  | .inferType => .infer
  | _ => .other

def named : Kind → Bool
  | .propertyDeclaration | .propertySignature | .methodDeclaration | .getAccessor | .setAccessor =>
    true
  | _ => false

def ctorStart (n : Node) : Nat :=
  ((n.itemsAt "modifiers").map fun xs => xs.span.stop).getD n.span.start

def member (env : CheckEnv) (n : Node) : Option Span :=
  if named n.kind then (n.atRole "name").map Node.span
  else if n.kind == .«constructor» then
    (OperandCheck.tokenAt env (ctorStart n)).map fun token => ⟨n.span.start, token.stop⟩
  else some n.span

theorem member_eq (env : CheckEnv) (n : Node) :
    firstMemberSpan env n = (n.atRole "members").bind (member env) := by
  unfold firstMemberSpan
  cases n.atRole "members" with
  | none => rfl
  | some m =>
    simp only [Option.bind_eq_bind, Option.bind_some, member]
    cases m.kind <;> try rfl
    all_goals first
    | cases m.atRole "name" <;> rfl
    | simp only [ctorStart, OperandCheck.tokenAt, named, Bool.false_eq_true, beq_self_eq_true,
        ↓reduceIte]
      cases Initial.scan env.src
        (((m.itemsAt "modifiers").map fun xs => xs.span.stop).getD m.span.start)
        .normal env.kind.mode <;> rfl

def permits (path : List Ancestor) : Bool :=
  path.any fun a => a.parent.kind == .conditionalType && a.role == "extendsType"

def report (env : CheckEnv) (owner : Node) (mapped : Bool) : Answer :=
  (firstMemberSpan env owner).map fun span =>
    if mapped then (⟨"mapped_member", by decide⟩, span)
    else (⟨"mapped_property", by decide⟩, span)

def property (env : CheckEnv) (n : Node) (outer : Option Node) : Answer := do
  let key ← n.atRole "name"
  guard key.mappedPropertyName
  let owner ← outer
  guard (owner.kind != .mappedType)
  report env owner false

def classify (env : CheckEnv) (n : Node) (path : List Ancestor) : Answer :=
  match target n.kind with
  | .mapped => report env n true
  | .property => property env n (path.head?.map Ancestor.parent)
  | .infer => if permits path then none else some (⟨"infer", by decide⟩, n.span)
  | .other => none

theorem classifier (env : CheckEnv) (n : Node) (path : List Ancestor) :
    typeContextIssue env ⟨n,path⟩ = classify env n path := by
  simp only [typeContextIssue, classify]
  cases n.kind <;> try rfl
  case mappedType =>
    unfold report
    cases firstMemberSpan env n <;> rfl
  case inferType =>
    unfold permits
    cases path.any (fun a => a.parent.kind == .conditionalType && a.role == "extendsType") <;> rfl
  all_goals
    simp only [target, property, report]
    cases n.atRole "name" with
    | none => rfl
    | some key =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases key.mappedPropertyName with
      | false => rfl
      | true =>
        cases path.head? with
        | none => rfl
        | some a =>
          simp only [Option.map_some, show (guard True : Option Unit) = some () from rfl,
            Option.bind_some]
          cases a.parent.kind != .mappedType <;> cases firstMemberSpan env a.parent <;> rfl

end Spec.TypeScript.Full.TypeContext
