import Spec.TypeScript.Full.CheckDynamicName

namespace Spec.TypeScript.Full.DynamicName

def keyed (n : Node) : Option (Node × Node) :=
  (n.atRole "name").bind fun key =>
    if key.kind == .computedPropertyName then (key.atRole "expression").map (key, ·) else none

def labelled (n : Node) (use : NameUse) (owner : Kind) (span : Span) :
    Option (Alternative .dynamic_name × Span) :=
  (memberLabel n use owner).map (·, span)

def chosen (n : Node) (outer : Option Kind) (key expr : Node) :
    NameUse → Option (Alternative .dynamic_name × Span)
  | .enumMember =>
    if expr.kind.literalKey then none else some (⟨"enum_member", by decide⟩, key.span)
  | .property =>
    if expr.nameable then none
    else if key.mappedPropertyName then none
    else outer.bind (labelled n .property · key.span)
  | .method =>
    if expr.nameable then none else outer.bind (labelled n .method · key.span)

theorem issue_eq (env : CheckEnv) (n : Node) (path : List Ancestor) :
    dynamicNameIssue env ⟨n, path⟩ = n.kind.nameUse.bind fun use =>
      (keyed n).bind fun p => chosen n (path.head?.map (·.parent.kind)) p.1 p.2 use := by
  unfold dynamicNameIssue keyed chosen labelled
  cases n.kind.nameUse with
  | none => rfl
  | some use =>
    cases n.atRole "name" with
    | none => rfl
    | some key =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases key.kind == .computedPropertyName with
      | false => rfl
      | true =>
        cases key.atRole "expression" with
        | none => rfl
        | some expr =>
          cases use with
          | enumMember => cases h : expr.kind.literalKey <;> simp [guard, h]
          | property =>
            cases path.head? with
            | none => simp [guard]
            | some a =>
              cases h : expr.nameable <;> cases m : key.mappedPropertyName <;>
                cases l : memberLabel n .property a.parent.kind <;> simp [guard, h, m, l]
          | method =>
            cases path.head? with
            | none => simp [guard]
            | some a =>
              cases h : expr.nameable <;>
                cases l : memberLabel n .method a.parent.kind <;> simp [guard, h, l]

end Spec.TypeScript.Full.DynamicName
