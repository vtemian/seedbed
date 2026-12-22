import Spec.TypeScript.Full.Traversal
import Spec.TypeScript.Lexical.Scan

namespace Spec.TypeScript.Full

def Node.documentationOnly (n : Node) : Option Span :=
  match n.kind with
  | .jSDocAllType | .jSDocUnknownType | .jSDocFunctionType | .jSDocVariadicType => some n.span
  | _ => none

def Node.jsdocOperator (isPostfix : Bool) : Node → Option Span
  | .mk span .jSDocNullableType (.child _ (.flag post .nil)) _
  | .mk span .jSDocNonNullableType (.child _ (.flag post .nil)) _ =>
    if post == isPostfix then some span else none
  | _ => none

def dottedTypeArguments (src : Source) (mode : Mode) : Node → Option Span
  | .mk _ .typeReference (.child name (.optionalMany (some _) .nil)) _ =>
    match Initial.scan src name.span.stop .normal mode with
    | .ok t => if t.kind == .dot then some t.span else none
    | .error _ => none
  | _ => none

structure NodeCheck (r : Rule) where
  alternative : Alternative r
  run : Source → Mode → Node → Option Span

def Node.privateEnumName : Node → Option Span
  | .mk _ .enumMember (.child key _) _ =>
    if key.kind == .privateIdentifier then some key.span else none
  | _ => none

def enumMemberChecks : List (NodeCheck .enum_member_check) :=
  [⟨⟨"private_name", by decide⟩, fun _ _ => Node.privateEnumName⟩]

theorem enumMemberChecks_complete :
    enumMemberChecks.map (·.alternative) = Rule.enum_member_check.choices := by decide +kernel

theorem Node.privateEnumName_member (span : Span) (key : Node) (init : Option Node) (flags : Flags) :
    (Node.mk span .enumMember (.child key (.optional init .nil)) flags).privateEnumName =
      if key.kind == .privateIdentifier then some key.span else none := rfl

def Node.privateEnumNames (tree : Node) : List Span :=
  tree.preorder.filterMap Node.privateEnumName

theorem Node.privateEnumNames_mem {tree : Node} {s : Span} :
    s ∈ tree.privateEnumNames ↔
      ∃ n ∈ tree.preorder, n.privateEnumName = some s := by
  simp [privateEnumNames]

def jsdocChecks : List (NodeCheck .jsdoc_type_check) :=
  [⟨⟨"documentation_only", by decide⟩, fun _ _ => Node.documentationOnly⟩,
   ⟨⟨"prefix", by decide⟩, fun _ _ => Node.jsdocOperator false⟩,
   ⟨⟨"postfix", by decide⟩, fun _ _ => Node.jsdocOperator true⟩,
   ⟨⟨"dotted_arguments", by decide⟩, dottedTypeArguments⟩]

theorem jsdocChecks_complete :
    jsdocChecks.map (·.alternative) = Rule.jsdoc_type_check.choices := by decide +kernel

abbrev JSDocIssue := Alternative .jsdoc_type_check × Span

def jsdocIssue (src : Source) (mode : Mode) (node : Node) : Option JSDocIssue :=
  jsdocChecks.findSome? fun check =>
    (check.run src mode node).map (fun span => (check.alternative, span))

def firstJSDocIssue (src : Source) (mode : Mode) (tree : Node) : Option JSDocIssue :=
  tree.preorder.findSome? (jsdocIssue src mode)

variable {src : Source} {mode : Mode} {tree : Node} {issue : JSDocIssue}

theorem firstJSDocIssue_none :
    firstJSDocIssue src mode tree = none ↔
      ∀ n ∈ tree.preorder, ∀ c ∈ jsdocChecks, c.run src mode n = none := by
  simp [firstJSDocIssue, jsdocIssue, List.findSome?_eq_none_iff]

theorem firstJSDocIssue_some :
    firstJSDocIssue src mode tree = some issue ↔
      ∃ before n after, tree.preorder = before ++ n :: after ∧
        jsdocIssue src mode n = some issue ∧ ∀ x ∈ before, jsdocIssue src mode x = none := by
  exact List.findSome?_eq_some_iff

end Spec.TypeScript.Full
