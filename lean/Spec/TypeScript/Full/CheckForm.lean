import Spec.TypeScript.Full.CheckAmbient
import Spec.TypeScript.Full.CheckPattern
import Spec.TypeScript.Full.CheckResource
import Spec.TypeScript.Full.CheckDynamicName

namespace Spec.TypeScript.Full

abbrev FormAnswer := Option (Alternative .form_check × Span)

def importModifier (n : Node) : FormAnswer :=
  match n.childrenAt "modifiers" with
  | [m] => if m.kind == .exportKeyword then some (⟨"import_modifier", by decide⟩, m.span) else none
  | _ => none

def assignmentModifier (n : Node) : FormAnswer :=
  match n.childrenAt "modifiers" with
  | [m] =>
    if m.kind == .exportKeyword || m.kind == .declareKeyword then
      some (⟨"assignment_modifier", by decide⟩, m.span)
    else none
  | [m, d] =>
    if m.kind == .exportKeyword && d.kind == .declareKeyword then
      some (⟨"assignment_modifier", by decide⟩, m.span)
    else none
  | _ => none

def objectAccessor (n : Node) : FormAnswer :=
  ((n.childrenAt "modifiers").find? (·.kind != .decorator)).map fun m =>
    (⟨"object_accessor", by decide⟩, m.span)

def typeAccessor (n : Node) : FormAnswer :=
  if n.hasModifier .abstractKeyword then none
  else (n.atRole "body").map fun b => (⟨"type_accessor", by decide⟩, b.span)

def accessorForm (n : Node) (owner : Option Kind) : FormAnswer :=
  match owner with
  | some .objectLiteralExpression => objectAccessor n
  | some .interfaceDeclaration | some .typeLiteral => typeAccessor n
  | _ => none

def onlyStatement (path : List Ancestor) : Bool :=
  (path.find? (·.parent.kind != .labeledStatement)).any fun a =>
    a.parent.kind.iteration || a.parent.kind == .ifStatement || a.parent.kind == .withStatement

def unblockedType (n : Node) (path : List Ancestor) : FormAnswer :=
  if onlyStatement path then
    (n.atRole "name").map fun key => (⟨"unblocked_type", by decide⟩, key.span)
  else none

def breakBefore (env : CheckEnv) (pos : Nat) : Option Bool :=
  match Initial.scan env.src pos .normal env.kind.mode with
  | .error _ => none
  | .ok t =>
    if t.kind == .rightParen then
      match Initial.scan env.src t.span.stop .normal env.kind.mode with
      | .error _ => none
      | .ok arrow => some arrow.precedingLineBreak
    else some t.precedingLineBreak

def arrowHead (n : Node) : Option Nat :=
  match n.atRole "type" with
  | some t => some t.span.stop
  | none => (n.itemsAt "parameters").map (·.span.stop)

def arrowLine (env : CheckEnv) (n : Node) : FormAnswer := do
  let pos ← arrowHead n
  let broken ← breakBefore env pos
  guard broken
  return (⟨"arrow_line_break", by decide⟩, (← n.atRole "equalsGreaterThanToken").span)

def emptyBranch (n : Node) : FormAnswer := do
  let body ← n.atRole "thenStatement"
  guard (body.kind == .emptyStatement)
  return (⟨"empty_branch", by decide⟩, body.span)

def catchInitializer (env : CheckEnv) (n : Node) : FormAnswer := do
  let v ← n.atRole "variableDeclaration"
  guard (!v.hasRole "type")
  return (⟨"catch_initializer", by decide⟩, ← env.firstToken (← v.atRole "initializer"))

def unnamedClass (env : CheckEnv) (n : Node) : FormAnswer := do
  guard (!n.hasRole "name" && !n.hasModifier .defaultKeyword)
  return (⟨"unnamed_class", by decide⟩, ← env.firstToken n)

def Kind.constantOperand : Kind → Bool
  | .stringLiteral | .noSubstitutionTemplateLiteral | .numericLiteral | .bigIntLiteral
  | .trueKeyword | .falseKeyword | .arrayLiteralExpression | .objectLiteralExpression
  | .templateExpression | .propertyAccessExpression | .elementAccessExpression => true
  | _ => false

def Node.constantOperand (n : Node) : Bool :=
  n.kind.constantOperand || ambientNumber n || n.signedNumber

def constantType (src : Source) (t : Node) : Bool :=
  t.kind == .typeReference && !t.hasRole "typeArguments" &&
    (t.atRole "typeName").any (·.identifierIs src "const")

def constantAssertion (env : CheckEnv) (n : Node) : FormAnswer := do
  guard (constantType env.src (← n.atRole "type"))
  let expr ← n.atRole "expression"
  guard (!expr.withoutParens.constantOperand)
  return (⟨"const_assertion", by decide⟩, ← operandSpan env expr)

def privateProperty (n : Node) : FormAnswer := do
  let key ← n.atRole "name"
  guard (key.kind == .privateIdentifier)
  return (⟨"private_property", by decide⟩, key.span)

def privateMethod (n : Node) (path : List Ancestor) : FormAnswer := do
  let key ← n.atRole "name"
  guard (key.kind == .privateIdentifier && !path.any (·.parent.kind.classLike))
  return (⟨"private_method", by decide⟩, n.span)

def formIssue (env : CheckEnv) (v : Visit) : Option (Alternative .form_check × Span) :=
  match v.node.kind with
  | .importDeclaration => importModifier v.node
  | .exportAssignment => assignmentModifier v.node
  | .getAccessor | .setAccessor => accessorForm v.node (v.path.head?.map (·.parent.kind))
  | .interfaceDeclaration | .typeAliasDeclaration => unblockedType v.node v.path
  | .arrowFunction => arrowLine env v.node
  | .ifStatement => emptyBranch v.node
  | .catchClause => catchInitializer env v.node
  | .classDeclaration => unnamedClass env v.node
  | .asExpression | .typeAssertionExpression => constantAssertion env v.node
  | .propertySignature => privateProperty v.node
  | .methodSignature => privateMethod v.node v.path
  | _ => none

def formChecks : List SyntaxCheck :=
  [.fromChoice formIssue rfl ⟨"import_modifier", by decide⟩,
   .fromChoice formIssue rfl ⟨"assignment_modifier", by decide⟩,
   .fromChoice formIssue rfl ⟨"object_accessor", by decide⟩,
   .fromChoice formIssue rfl ⟨"type_accessor", by decide⟩,
   .fromChoice formIssue rfl ⟨"unblocked_type", by decide⟩,
   .fromChoice formIssue rfl ⟨"arrow_line_break", by decide⟩,
   .fromChoice formIssue rfl ⟨"empty_branch", by decide⟩,
   .fromChoice formIssue rfl ⟨"catch_initializer", by decide⟩,
   .fromChoice formIssue rfl ⟨"unnamed_class", by decide⟩,
   .fromChoice formIssue rfl ⟨"const_assertion", by decide⟩,
   .fromChoice formIssue rfl ⟨"private_property", by decide⟩,
   .fromChoice formIssue rfl ⟨"private_method", by decide⟩]

private def formResult (text : String) (kind : FileKind := .ts) : Option String := do
  let .ok f := parseFile (Initial.ascii text) kind | none
  return ((f.checkWith formChecks).map fun i => i.alternative.val).getD "pass"

example : formResult "export import a from 'm';" = some "import_modifier" := by decide +kernel
example : formResult "import a from 'm';" = some "pass" := by decide +kernel
example : formResult "declare export = x;" = some "assignment_modifier" := by decide +kernel
example : formResult "export = x;" = some "pass" := by decide +kernel
example : formResult "({public get x(){}});" = some "object_accessor" := by decide +kernel
example : formResult "class C{public get x(){}}" = some "pass" := by decide +kernel
example : formResult "interface I{get x(){}}" = some "type_accessor" := by decide +kernel
example : formResult "interface I{get x():T}" = some "pass" := by decide +kernel
example : formResult "if(x)type T=U;" = some "unblocked_type" := by decide +kernel
example : formResult "if(x){type T=U;}" = some "pass" := by decide +kernel
example : formResult "(x)\n=>x;" = some "arrow_line_break" := by decide +kernel
example : formResult "(x)=>\nx;" = some "pass" := by decide +kernel
example : formResult "if(x);" = some "empty_branch" := by decide +kernel
example : formResult "if(x){}else;" = some "pass" := by decide +kernel
example : formResult "try{}catch(e=1){}" = some "catch_initializer" := by decide +kernel
example : formResult "try{}catch(e){}" = some "pass" := by decide +kernel
example : formResult "export class{}" = some "unnamed_class" := by decide +kernel
example : formResult "export default class{}" = some "pass" := by decide +kernel
example : formResult "x as const;" = some "const_assertion" := by decide +kernel
example : formResult "(-1) as const;" = some "pass" := by decide +kernel
example : formResult "class C{x:{#y:T}}" = some "private_property" := by decide +kernel
example : formResult "type T={#x():U};" = some "private_method" := by decide +kernel

end Spec.TypeScript.Full
