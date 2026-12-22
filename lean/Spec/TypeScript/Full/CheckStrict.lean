import Spec.TypeScript.Full.CheckDirectives
import Spec.TypeScript.Full.Rules.Expression

namespace Spec.TypeScript.Full

def Ancestor.identifierName (a : Ancestor) : Bool :=
  match a.parent.kind with
  | .propertyDeclaration | .propertySignature | .methodDeclaration | .methodSignature
  | .getAccessor | .setAccessor | .enumMember | .propertyAssignment | .propertyAccessExpression =>
    a.role == "name"
  | .qualifiedName => a.role == "right"
  | .bindingElement | .importSpecifier => a.role == "propertyName"
  | .exportSpecifier | .jsxAttribute | .jsxSelfClosingElement | .jsxOpeningElement
  | .jsxClosingElement => true
  | _ => false

private def Kind.thisContainer (k : Kind) : Bool :=
  k.jumpBoundary || [Kind.moduleDeclaration, .propertyDeclaration, .propertySignature,
    .methodSignature, .callSignature, .constructSignature, .indexSignature, .enumDeclaration].contains k

private def skipContainers (k : Kind) (path : List Ancestor) : Nat :=
  match k, path with
  | .computedPropertyName, _ => 2
  | .decorator, p :: m :: _ =>
    if p.parent.kind == .parameter && m.parent.kind.callable then 2
    else if p.parent.kind.thisContainer then 1 else 0
  | _, _ => 0

def nearestContainer (arrows : Bool) : Nat → List Ancestor → Option Kind
  | _, [] => none
  | skip + 1, _ :: rest => nearestContainer arrows skip rest
  | 0, a :: rest =>
    let k := a.parent.kind
    if k.thisContainer && (arrows || k != .arrowFunction) then some k
    else nearestContainer arrows (skipContainers k rest) rest

private def topLevelPath (path : List Ancestor) : Bool :=
  (nearestContainer true 0 path).isNone

def Visit.topLevel (v : Visit) : Bool :=
  match v.path with
  | a :: rest =>
    if a.role == "name" && (a.parent.kind == .functionDeclaration || a.parent.kind == .classDeclaration)
    then topLevelPath rest else topLevelPath v.path
  | [] => true

private def contextualName (future : Bool) (env : CheckEnv) (v : Visit) : Option Span := do
  let n := v.node
  guard (n.kind == .identifier && !n.flags.ambient && !v.path.head?.any Ancestor.identifierName)
  let name ← replayName env.src n.span.start n.span.stop
  let reserved := futureReservedWords.any (fun w => name == Initial.ascii w) && v.strict env
  if future then guard reserved
  else
    guard (!reserved && ((name == Initial.ascii "await" &&
      ((env.externalModule && v.topLevel) || n.flags.awaitContext)) ||
      (name == Initial.ascii "yield" && n.flags.yieldContext)))
  return n.span

def Node.isAssignment (n : Node) : Bool :=
  n.kind == .binaryExpression && (n.atRole "operatorToken").any fun op =>
    assignmentOps.any (·.kind == op.kind)

def Node.writesOperand : Node → Bool
  | .mk _ .prefixUnaryExpression (.token op _ _) _ => op == .increment || op == .decrement
  | n => n.kind == .postfixUnaryExpression

private def restrictedName (env : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.identifierIs env.src "eval" || v.node.identifierIs env.src "arguments")
  let a ← v.path.head?
  let binding := match a.parent.kind with
    | .variableDeclaration | .bindingElement => true
    | .parameter | .functionDeclaration | .functionExpression => !a.parent.flags.ambient
    | _ => false
  guard ((a.role == "name" && binding) || (a.role == "operand" && a.parent.writesOperand) ||
    (a.role == "left" && a.parent.isAssignment))
  guard (v.strict env)
  return v.node.span

private def withStatementIssue (env : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == .withStatement && v.strict env)
  let .ok t := Initial.scan env.src v.node.span.start .normal env.kind.mode | none
  return t.span

private def deletedName (env : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == .deleteExpression && v.strict env)
  let name ← v.node.atRole "expression"
  guard (name.kind == .identifier)
  return name.span

private def declarationLabel (env : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == .labeledStatement && v.strict env)
  let stmt ← v.node.atRole "statement"
  guard ([Kind.functionDeclaration, .classDeclaration, .interfaceDeclaration, .typeAliasDeclaration,
    .enumDeclaration, .moduleDeclaration, .importDeclaration, .importEqualsDeclaration,
    .exportDeclaration, .exportAssignment, .namespaceExportDeclaration, .variableStatement].contains stmt.kind)
  return (← v.node.atRole "label").span

def strictChecks : List SyntaxCheck :=
  [⟨.strict_names, ⟨"reserved", by decide⟩, rfl, contextualName true⟩,
   ⟨.strict_names, ⟨"contextual", by decide⟩, rfl, contextualName false⟩,
   ⟨.strict_names, ⟨"restricted", by decide⟩, rfl, restrictedName⟩,
   ⟨.strict_names, ⟨"with_statement", by decide⟩, rfl, withStatementIssue⟩,
   ⟨.strict_names, ⟨"delete_identifier", by decide⟩, rfl, deletedName⟩,
   ⟨.strict_names, ⟨"labelled_declaration", by decide⟩, rfl, declarationLabel⟩]

private def strictResult (text : String) : Option String := do
  let .ok f := parseFile (Initial.ascii text) .ts | none
  return ((f.checkWith strictChecks).map fun i => i.alternative.val).getD "pass"

example : strictResult "var package;" = some "pass" := by decide +kernel
example : strictResult "export {};var package;" = some "reserved" := by decide +kernel
example : strictResult "export {};o.package;" = some "pass" := by decide +kernel
example : strictResult "export {};var await;" = some "contextual" := by decide +kernel
example : strictResult "'use strict';eval++;" = some "restricted" := by decide +kernel
example : strictResult "'use strict';with(x){}" = some "with_statement" := by decide +kernel
example : strictResult "'use strict';delete x;" = some "delete_identifier" := by decide +kernel
example : strictResult "'use strict';l:var x;" = some "labelled_declaration" := by decide +kernel

end Spec.TypeScript.Full
