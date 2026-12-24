import Spec.TypeScript.Full.CheckReceiver

namespace Spec.TypeScript.Full.PropertyCheck

def declares (k : Kind) : Bool :=
  k.visibility || k == .readonlyKeyword || k == .overrideKeyword

abbrev Answer := Option (Alternative .parameter_property × Span)

def classify (src : Source) (n : Node) (built : Bool) : Answer :=
  (n.atRole "name").bind fun name =>
    if name.kind.bindingPattern then some (⟨"pattern", by decide⟩, n.span)
    else if n.hasRole "dotDotDotToken" then some (⟨"rest", by decide⟩, n.span)
    else if !built then some (⟨"owner", by decide⟩, n.span)
    else if name.identifierIs src "constructor" then some (⟨"name", by decide⟩, name.span)
    else none

def issue (env : CheckEnv) (v : Visit) : Answer :=
  if v.node.kind == .parameter && (v.node.childrenAt "modifiers").any (fun m => declares m.kind) then
    (v.path.head?.map Ancestor.parent).bind fun owner =>
      if owner.kind.signature then
        classify env.src v.node (owner.kind == .«constructor» && owner.hasRole "body")
      else none
  else none

private def settled (pattern rest missing spelled : Bool) (whole name : Span) : Answer := do
  if pattern then return (⟨"pattern", by decide⟩, whole)
  if rest then return (⟨"rest", by decide⟩, whole)
  if missing then return (⟨"owner", by decide⟩, whole)
  guard spelled
  return (⟨"name", by decide⟩, name)

private def named (src : Source) (missing : Bool) (n : Node) : Answer := do
  let name ← n.atRole "name"
  settled name.kind.bindingPattern (n.hasRole "dotDotDotToken") missing
    (name.identifierIs src "constructor") n.span name.span

private theorem named_eq (src : Source) (n : Node) (built : Bool) :
    named src (!built) n = classify src n built := by
  unfold named classify
  cases n.atRole "name" with
  | none => rfl
  | some name =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    generalize name.kind.bindingPattern = pattern
    generalize n.hasRole "dotDotDotToken" = rest
    generalize name.identifierIs src "constructor" = spelled
    cases pattern <;> cases rest <;> cases built <;> cases spelled <;> rfl

theorem issue_eq (env : CheckEnv) (v : Visit) : propertyIssue env v = issue env v := by
  have shape : propertyIssue env v = (do
      guard (v.node.kind == .parameter)
      guard ((v.node.childrenAt "modifiers").any fun m => declares m.kind)
      let owner := (← v.path.head?).parent
      guard owner.kind.signature
      named env.src (owner.kind != .«constructor» || !(owner.hasRole "body")) v.node) := rfl
  have built (owner : Node) : (owner.kind != .«constructor» || !(owner.hasRole "body")) =
      !(owner.kind == .«constructor» && owner.hasRole "body") := by
    rw [Bool.not_and]
    rfl
  rw [shape, issue]
  simp only [built, named_eq]
  cases v.node.kind == .parameter with
  | false => rfl
  | true =>
    cases (v.node.childrenAt "modifiers").any fun m => declares m.kind with
    | false => rfl
    | true =>
      cases v.path.head? with
      | none => rfl
      | some a =>
        change (do
          guard a.parent.kind.signature
          classify env.src v.node
            (a.parent.kind == .«constructor» && a.parent.hasRole "body") : Answer) =
          if a.parent.kind.signature then _ else _
        cases a.parent.kind.signature <;> rfl

end Spec.TypeScript.Full.PropertyCheck
