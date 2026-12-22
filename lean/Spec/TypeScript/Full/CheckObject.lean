import Spec.TypeScript.Full.CheckTarget
import Spec.TypeScript.Full.NumberKey
import Spec.TypeScript.Lexical.TemplateProjection

namespace Spec.TypeScript.Full

private def literalKey (src : Source) (n : Node) : Option (List Nat) :=
  match n.kind with
  | .numericLiteral => NumberKey.read src n.span
  | .stringLiteral => (replayStringLiteral src n.span).map StringLiteral.value
  | .noSubstitutionTemplateLiteral =>
    (replayTemplateLiteral src n.span).map (TemplateLiteral.value src)
  | _ => none

private def computedKey (src : Source) : Node → Option (List Nat)
  | .mk _ .prefixUnaryExpression (.token op _ (.child arg .nil)) _ => do
    guard ((op == .minus || op == .plus) && arg.kind == .numericLiteral)
    let key ← literalKey src arg
    return if op == .minus then 45 :: key else key
  | n => literalKey src n

def Node.propertyKey (src : Source) (n : Node) : Option (List Nat) :=
  match n.kind with
  | .identifier => (replayName src n.span.start n.span.stop).map (·.flatMap utf16)
  | .computedPropertyName => (n.atRole "expression").bind (computedKey src)
  | _ => literalKey src n

private def Kind.dataProperty (k : Kind) : Bool :=
  k == .propertyAssignment || k == .shorthandPropertyAssignment

private def Kind.accessorMember (k : Kind) : Bool :=
  k == .getAccessor || k == .setAccessor

private def collision (kind : Kind) (previous : List Kind) : Option (Alternative .object_check) := do
  let first ← previous.head?
  if first.dataProperty && kind.dataProperty then return ⟨"duplicate_data", by decide⟩
  if first == .methodDeclaration && kind == first then return ⟨"duplicate_method", by decide⟩
  if first.accessorMember && kind.accessorMember then
    guard (previous.contains kind)
    return ⟨"duplicate_accessor", by decide⟩
  return ⟨"conflict", by decide⟩

private def firstDuplicate (src : Source) :
    List (List Nat × Kind) → List Node → Option (Alternative .object_check × Span)
  | _, [] => none
  | seen, p :: rest =>
    match p.atRole "name" with
    | none => firstDuplicate src seen rest
    | some name =>
      match name.propertyKey src with
      | none => firstDuplicate src seen rest
      | some key =>
        let prior := seen.filterMap fun e => if e.1 == key then some e.2 else none
        match collision p.kind prior with
        | some issue => some (issue, name.span)
        | none => firstDuplicate src ((key, p.kind) :: seen) rest

private def duplicateCheck (label : Alternative .object_check) : SyntaxCheck :=
  ⟨.object_check, label, rfl, fun env v => do
    guard (v.node.kind == .objectLiteralExpression && !assignmentPath v.path)
    let (found, span) ← firstDuplicate env.src [] (v.node.childrenAt "properties")
    guard (found == label)
    return span⟩

private def coverDefault (_ : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == .shorthandPropertyAssignment)
  let a :: outer := v.path | none
  guard (a.parent.kind == .objectLiteralExpression && !assignmentPath outer)
  return (← v.node.atRole "equalsToken").span

private def badMarker (field : String) (_ : CheckEnv) (v : Visit) : Option Span := do
  guard v.node.kind.dataProperty
  return (← v.node.atRole field).span

private def badKey (kind : Kind) (_ : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == kind)
  let a :: b :: _ := v.path | none
  guard (a.role == "name" && b.parent.kind == .objectLiteralExpression)
  guard (kind == .privateIdentifier || a.parent.kind.dataProperty)
  return v.node.span

private def computedComma (_ : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == .computedPropertyName)
  let a ← v.path.head?
  let owner := a.parent.kind
  guard (owner.dataProperty || owner.accessorMember ||
    [Kind.methodDeclaration, .methodSignature, .propertyDeclaration, .propertySignature].contains owner)
  let expr ← v.node.atRole "expression"
  guard ((expr.atRole "operatorToken").any (·.kind == .commaToken))
  return expr.span

def objectChecks : List SyntaxCheck :=
  [⟨.object_check, ⟨"cover_default", by decide⟩, rfl, coverDefault⟩,
   duplicateCheck ⟨"duplicate_data", by decide⟩,
   duplicateCheck ⟨"duplicate_method", by decide⟩,
   duplicateCheck ⟨"duplicate_accessor", by decide⟩,
   duplicateCheck ⟨"conflict", by decide⟩,
   ⟨.object_check, ⟨"optional", by decide⟩, rfl, badMarker "questionToken"⟩,
   ⟨.object_check, ⟨"definite", by decide⟩, rfl, badMarker "exclamationToken"⟩,
   ⟨.object_check, ⟨"private_name", by decide⟩, rfl, badKey .privateIdentifier⟩,
   ⟨.object_check, ⟨"bigint_name", by decide⟩, rfl, badKey .bigIntLiteral⟩,
   ⟨.object_check, ⟨"computed_comma", by decide⟩, rfl, computedComma⟩]

private def objectResult (text : String) (kind : FileKind := .ts) : Option String := do
  let .ok f := parseFile (Initial.ascii text) kind | none
  return ((f.checkWith (objectChecks)).map fun i => i.alternative.val).getD "pass"

example : objectResult "({x=0});" =
    some "cover_default" := by decide +kernel
example : objectResult "({x=0}=v);" =
    some "pass" := by decide +kernel
example : objectResult "({x:1,'x':2});" =
    some "duplicate_data" := by decide +kernel
example : objectResult "({x:a,x:b}=v);" =
    some "pass" := by decide +kernel
example : objectResult "({f(){},f(){}});" =
    some "duplicate_method" := by decide +kernel
example : objectResult "({get x(){},get x(){}});" =
    some "duplicate_accessor" := by decide +kernel
example : objectResult "({get x(){},set x(v){}});" =
    some "pass" := by decide +kernel
example : objectResult "({x:1,get x(){}});" =
    some "conflict" := by decide +kernel
example : objectResult "({x?:1});" =
    some "optional" := by decide +kernel
example : objectResult "({x!});" =
    some "definite" := by decide +kernel
example : objectResult "({#x:1});" =
    some "private_name" := by decide +kernel
example : objectResult "({12n:x});" =
    some "bigint_name" := by decide +kernel
example : objectResult "({[a,b]:x});" =
    some "computed_comma" := by decide +kernel

end Spec.TypeScript.Full
