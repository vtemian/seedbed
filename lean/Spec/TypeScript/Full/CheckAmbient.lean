import Spec.TypeScript.Full.CheckHeritage

namespace Spec.TypeScript.Full

def CheckEnv.firstToken (env : CheckEnv) (n : Node) : Option Span := do
  let .ok t := Initial.scan env.src n.span.start .normal env.kind.mode | none
  return t.span

private def needsDeclare (n : Node) : Bool :=
  [Kind.classDeclaration, .functionDeclaration, .enumDeclaration, .moduleDeclaration,
    .variableStatement].contains n.kind &&
    !(n.hasModifier .declareKeyword || n.hasModifier .exportKeyword || n.hasModifier .defaultKeyword)

private def executableStatement : Kind → Bool
  | .block | .emptyStatement | .expressionStatement | .debuggerStatement
  | .ifStatement | .doStatement | .whileStatement | .forStatement | .forInStatement
  | .forOfStatement | .continueStatement | .breakStatement | .returnStatement
  | .withStatement | .switchStatement | .labeledStatement | .throwStatement | .tryStatement => true
  | _ => false

private def ambientNumber : Node → Bool
  | .mk _ .prefixUnaryExpression (.token .minus _ (.child n .nil)) _ =>
    n.kind == .numericLiteral || n.kind == .bigIntLiteral
  | n => n.kind == .numericLiteral || n.kind == .bigIntLiteral

private def ambientLiteral (n : Node) : Bool :=
  ambientNumber n || [Kind.trueKeyword, .falseKeyword, .stringLiteral,
    .noSubstitutionTemplateLiteral].contains n.kind

private def enumIndex : Node → Bool
  | .mk _ .prefixUnaryExpression (.token .minus _ (.child n .nil)) _ => n.kind == .numericLiteral
  | n => [Kind.stringLiteral, .noSubstitutionTemplateLiteral, .numericLiteral].contains n.kind

private def possibleEnum (n : Node) : Bool :=
  (n.atRole "expression").any (·.entityNameExpression) &&
    (n.kind == .propertyAccessExpression ||
      (n.kind == .elementAccessExpression && (n.atRole "argumentExpression").any enumIndex))

private def ambientInitialValue (env : CheckEnv) (v : Visit) :
    Option (Alternative .ambient_check × Span) := do
  let n := v.node
  guard (n.kind == .variableDeclaration || n.kind == .propertyDeclaration)
  let init ← n.atRole "initializer"
  let a :: b :: _ := v.path | none
  guard (!(n.kind == .variableDeclaration && b.parent.kind.iterationBinding))
  let constant := n.hasModifier .readonlyKeyword ||
    a.parent.flags.declarationKind == some .const
  if constant && !(n.hasRole "type") then
    guard (!ambientLiteral init && !possibleEnum init)
    return (⟨"constant", by decide⟩, ← operandSpan env init)
  return (⟨"initializer", by decide⟩, ← operandSpan env init)

private def ambientIssue (env : CheckEnv) (v : Visit) :
    Option (Alternative .ambient_check × Span) := do
  let n := v.node
  if n.kind == .sourceFile then
    guard env.kind.ambient
    let decl ← (n.childrenAt "statements").find? needsDeclare
    return (⟨"declare", by decide⟩, ← env.firstToken decl)
  guard n.flags.ambient
  let a ← v.path.head?
  if a.parent.kind == .moduleBlock && a.parent.flags.ambient then
    if let some m := (n.childrenAt "modifiers").find? (·.kind == .declareKeyword) then
      return (⟨"redundant", by decide⟩, m.span)
  if n.kind == .block && a.parent.kind.callable && a.role == "body" then
    return (⟨"implementation", by decide⟩, ← env.firstToken n)
  if a.role == "statements" && executableStatement n.kind &&
      [Kind.sourceFile, .moduleBlock, .block].contains a.parent.kind then
    let first ← (a.parent.childrenAt "statements").find? (fun s => executableStatement s.kind)
    guard (first.span == n.span)
    return (⟨"statement", by decide⟩, ← env.firstToken n)
  if n.kind == .exportAssignment then
    let e ← n.atRole "expression"
    guard (!e.entityNameExpression)
    return (⟨"assignment", by decide⟩, ← operandSpan env e)
  ambientInitialValue env v

def ambientChecks : List SyntaxCheck :=
  [.fromChoice ambientIssue rfl ⟨"declare", by decide⟩,
   .fromChoice ambientIssue rfl ⟨"implementation", by decide⟩,
   .fromChoice ambientIssue rfl ⟨"statement", by decide⟩,
   .fromChoice ambientIssue rfl ⟨"initializer", by decide⟩,
   .fromChoice ambientIssue rfl ⟨"constant", by decide⟩,
   .fromChoice ambientIssue rfl ⟨"redundant", by decide⟩,
   .fromChoice ambientIssue rfl ⟨"assignment", by decide⟩]

private def ambientResult (text : String) (kind : FileKind := .ts) : Option String := do
  let .ok f := parseFile (Initial.ascii text) kind | none
  return ((f.checkWith (ambientChecks)).map fun i => i.alternative.val).getD "pass"

example : ambientResult "let x:T" .dts =
    some "declare" := by decide +kernel
example : ambientResult "export let x:T" .dcts =
    some "pass" := by decide +kernel
example : ambientResult "declare function f(){}" =
    some "implementation" := by decide +kernel
example : ambientResult "declare namespace N{f();}" =
    some "statement" := by decide +kernel
example : ambientResult "declare let x=1" =
    some "initializer" := by decide +kernel
example : ambientResult "declare const x=+1" =
    some "constant" := by decide +kernel
example : ambientResult "declare const x=-1n" =
    some "pass" := by decide +kernel
example : ambientResult "declare const x=E.K" =
    some "pass" := by decide +kernel
example : ambientResult "declare namespace N{declare class C{}}" =
    some "redundant" := by decide +kernel
example : ambientResult "declare module 'm'{export = f();}" =
    some "assignment" := by decide +kernel
example : ambientResult "declare module 'm'{export = a.b;}" =
    some "pass" := by decide +kernel

end Spec.TypeScript.Full
