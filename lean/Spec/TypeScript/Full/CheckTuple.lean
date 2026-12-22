import Spec.TypeScript.Full.CheckSuite

namespace Spec.TypeScript.Full

private def restMember (n : Node) : Bool :=
  n.kind == .restType || (n.kind == .namedTupleMember && n.hasRole "dotDotDotToken")

private def restWrapper : Node → Bool
  | .mk _ .typeOperator (.token .kwReadonly _ _) _ => true
  | n => n.kind == .parenthesizedType || restMember n

private def arrayRest (n : Node) : Bool :=
  n.kind == .arrayType || n.children.attach.any fun x =>
    (if n.kind == .tupleType then restMember x.val else restWrapper n) && arrayRest x.val
termination_by sizeOf n
decreasing_by exact Node.child_lt x.property

private def tupleOrder : Bool → Bool → List Node → Option (Alternative .tuple_check × Span)
  | _, _, [] => none
  | seenOptional, seenRest, n :: tail => do
    if n.kind == .optionalType || (n.kind == .namedTupleMember && n.hasRole "questionToken") then
      if seenRest then return (⟨"optional_after_rest", by decide⟩, n.span)
      tupleOrder true seenRest tail
    else if restMember n then
      let fixedRest := arrayRest n
      if seenRest && fixedRest then return (⟨"repeated_rest", by decide⟩, n.span)
      tupleOrder seenOptional (seenRest || fixedRest) tail
    else
      if seenOptional then return (⟨"required", by decide⟩, n.span)
      tupleOrder seenOptional seenRest tail

private def optionalRest (_ : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == .namedTupleMember && restMember v.node && v.node.hasRole "questionToken")
  return v.node.span

private def tupleIssue (_ : CheckEnv) (v : Visit) : Option (Alternative .tuple_check × Span) := do
  let n := v.node
  if n.kind == .tupleType then
    tupleOrder false false n.children
  else
    guard (n.kind == .namedTupleMember)
    let t ← n.atRole "type"
    if t.kind == .optionalType then return (⟨"trailing_optional", by decide⟩, t.span)
    guard (t.kind == .restType)
    return (⟨"misplaced_rest", by decide⟩, t.span)

def tupleChecks : List SyntaxCheck :=
  [.fromChoice tupleIssue rfl ⟨"required", by decide⟩,
   .fromChoice tupleIssue rfl ⟨"repeated_rest", by decide⟩,
   .fromChoice tupleIssue rfl ⟨"optional_after_rest", by decide⟩,
   ⟨.tuple_check, ⟨"optional_rest", by decide⟩, rfl, optionalRest⟩,
   .fromChoice tupleIssue rfl ⟨"trailing_optional", by decide⟩,
   .fromChoice tupleIssue rfl ⟨"misplaced_rest", by decide⟩]

private def tupleResult (text : String) : Option (String × Span) := do
  let .ok file := parseFile (Initial.ascii text) .ts | none
  let some i := file.checkWith tupleChecks | return ("pass", ⟨0, 0⟩)
  return (i.alternative.val, i.span)

example : tupleResult "type X=[A?,b:B]" = some ("required", ⟨11, 14⟩) := by decide +kernel
example : tupleResult "type X=[...A[],...B[]]" =
    some ("repeated_rest", ⟨15, 21⟩) := by decide +kernel
example : tupleResult "type X=[...(A[]),b?:B]" =
    some ("optional_after_rest", ⟨17, 21⟩) := by decide +kernel
example : tupleResult "type X=[...x?:A[]]" =
    some ("optional_rest", ⟨8, 17⟩) := by decide +kernel
example : tupleResult "type X=[x:T?]" = some ("trailing_optional", ⟨10, 12⟩) := by decide +kernel
example : tupleResult "type X=[x:...T[]]" = some ("misplaced_rest", ⟨10, 16⟩) := by decide +kernel
example : tupleResult "type X=[...x:A[],B]" = some ("pass", ⟨0, 0⟩) := by decide +kernel
example : tupleResult "type X=[x?:A,...B[]]" = some ("pass", ⟨0, 0⟩) := by decide +kernel
example : tupleResult "type X<T extends A[]>=[...T,...T,B?]" =
    some ("pass", ⟨0, 0⟩) := by decide +kernel

end Spec.TypeScript.Full
