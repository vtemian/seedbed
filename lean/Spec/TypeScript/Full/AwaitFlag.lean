import Spec.TypeScript.Await
import Spec.TypeScript.Full.ChildRoles
import Spec.TypeScript.Lexical.Replay
import Spec.TypeScript.Lexical.Scan

namespace Spec.TypeScript.Full

def Node.identifierIs (src : Source) (word : String) (n : Node) : Bool :=
  n.kind == .identifier &&
    replayName src n.span.start n.span.stop == some (Initial.ascii word)

def Kind.passesAwait : Kind → Bool
  | .functionDeclaration | .functionExpression | .arrowFunction | .«constructor» => false
  | _ => true

private def Kind.hasBodyScope : Kind → Bool
  | .functionDeclaration | .functionExpression | .arrowFunction | .«constructor»
  | .methodDeclaration | .getAccessor | .setAccessor => true
  | _ => false

private def Kind.maskedName : Kind → Bool
  | .variableDeclaration | .bindingElement | .parameter
  | .functionDeclaration | .functionExpression | .methodDeclaration | .getAccessor | .setAccessor
  | .classDeclaration | .classExpression | .propertyDeclaration
  | .propertyAccessExpression | .propertyAssignment | .shorthandPropertyAssignment => true
  | _ => false

private def Kind.ignoresAwait : Kind → Bool
  | .moduleDeclaration | .enumDeclaration | .interfaceDeclaration | .typeAliasDeclaration
  | .importDeclaration | .importEqualsDeclaration | .importClause | .importSpecifier
  | .exportDeclaration | .exportAssignment | .namespaceExportDeclaration | .exportSpecifier
  | .namedImports | .namedExports | .namespaceImport | .namespaceExport | .externalModuleReference
  | .typeParameter | .typeReference | .typePredicate | .typeQuery | .typeLiteral | .importType
  | .mappedType | .indexedAccessType | .typeOperator | .conditionalType | .inferType
  | .unionType | .intersectionType | .literalType | .parenthesizedType | .tupleType
  | .arrayType | .restType | .optionalType | .namedTupleMember | .templateLiteralType
  | .templateLiteralTypeSpan | .functionType | .constructorType | .jSDocFunctionType
  | .jSDocNonNullableType | .jSDocNullableType | .jSDocOptionalType | .jSDocVariadicType
  | .callSignature | .constructSignature | .indexSignature | .methodSignature | .propertySignature => true
  | _ => false

def Node.acceptsAwait (src : Source) (n : Node) : Bool :=
  let has := fun key => n.childRoles.any fun (role, _) => role == key
  let declared := n.childRoles.any fun (role, c) => role == "modifiers" && c.kind == .declareKeyword
  match n.kind with
  | .variableStatement | .classDeclaration => !declared
  | .functionDeclaration => !declared && has "body"
  | .methodDeclaration | .getAccessor | .setAccessor | .«constructor» => has "body"
  | .parameter => !n.childRoles.any fun (key, c) => key == "name" && c.identifierIs src "this"
  | k => !k.ignoresAwait

def Kind.takesAwait (parent : Kind) (key : String) (child : Kind) : Bool :=
  child.passesAwait &&
    !(parent.hasBodyScope && key == "body") &&
    !(child == .identifier && (parent.maskedName && key == "name" ||
      parent == .bindingElement && key == "propertyName" ||
      parent == .qualifiedName && key == "right"))

def Node.possibleAwait (src : Source) (n : Node) : Bool :=
  n.identifierIs src "await" ||
    (n.acceptsAwait src && n.childRoles.attach.any fun x =>
      n.kind.takesAwait x.val.1 x.val.2.kind && x.val.2.possibleAwait src)
termination_by sizeOf n
decreasing_by exact Node.role_lt x.property

def Node.awaitMark (src : Source) (start : Nat) (n : Node) : Initial.AwaitMark :=
  ⟨start, n.possibleAwait src, n.flags.awaitContext⟩

def filePossibleAwait (src : Source) (statements : List Node) : Bool :=
  statements.any fun n => n.kind.passesAwait && n.possibleAwait src

theorem filePossibleAwait_iff {src : Source} {statements : List Node} :
    filePossibleAwait src statements = true ↔
      ∃ n ∈ statements, n.kind.passesAwait = true ∧ n.possibleAwait src = true := by
  simp [filePossibleAwait]

theorem Node.awaitMark_candidate (src : Source) (start : Nat) (n : Node) :
    (n.awaitMark src start).candidate = true ↔
      n.possibleAwait src = true ∧ n.flags.awaitContext = false := by
  simp [Initial.AwaitMark.candidate, awaitMark]

end Spec.TypeScript.Full
