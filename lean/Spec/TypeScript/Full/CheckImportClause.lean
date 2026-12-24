import Spec.TypeScript.Full.CheckAmbientModule

namespace Spec.TypeScript.Full

def Node.typeOnlyModule : Node → Bool
  | .mk _ .importDeclaration (.optionalMany _ (.optional (some
      (.mk _ .importClause (.flag typeOnly _) _)) _)) _ => typeOnly
  | .mk _ .exportDeclaration (.optionalMany _ (.flag typeOnly _)) _ => typeOnly
  | _ => false

private def typeSpecifier : Node → Bool
  | .mk _ .importSpecifier (.flag typeOnly _) _ | .mk _ .exportSpecifier (.flag typeOnly _) _ =>
    typeOnly
  | _ => false

private def clauseIssue (env : CheckEnv) (n : Node) :
    Option (Alternative .import_clause_check × Span) := do
  let .mk span .importClause (.flag _ (.optionalToken phase _ (.optional name (.optional rest _)))) _ := n
    | none
  if phase == some .kwDefer then
    if name.isSome then return (⟨"defer_default", by decide⟩, span)
    guard (rest.any (·.kind == .namedImports))
    return (⟨"defer_named", by decide⟩, span)
  guard (phase == some .kwType)
  let some bindings := rest | none
  if name.isSome then return (⟨"type_default", by decide⟩, span)
  let bad ← (bindings.childrenAt "elements").find? typeSpecifier
  return (⟨"type_import", by decide⟩, ← env.firstToken bad)

private def importClauseIssue (env : CheckEnv) (v : Visit) :
    Option (Alternative .import_clause_check × Span) := do
  let n := v.node
  if n.kind == .importClause then return ← clauseIssue env n
  if n.kind == .importDeclaration || n.kind == .importEqualsDeclaration then
    if let some d := (n.childrenAt "modifiers").find? (·.kind == .declareKeyword) then
      return (⟨"declare", by decide⟩, d.span)
    let .mk _ .importEqualsDeclaration (.optionalMany _ (.child _ (.flag true _))) _ := n | none
    guard n.externalSpecifier.isNone
    return (⟨"type_alias", by decide⟩, n.span)
  if n.kind == .exportDeclaration && n.typeOnlyModule then
    let names ← n.atRole "exportClause"
    let bad ← (names.childrenAt "elements").find? typeSpecifier
    return (⟨"type_export", by decide⟩, ← env.firstToken bad)
  guard (n.kind == .exportSpecifier)
  let _ :: decl :: _ := v.path | none
  guard (!decl.parent.hasRole "moduleSpecifier")
  let key ← n.atRole "propertyName"
  guard (key.kind == .stringLiteral)
  return (⟨"string_export", by decide⟩, key.span)

def importClauseChecks : List SyntaxCheck :=
  [.fromChoice importClauseIssue rfl ⟨"type_default", by decide⟩,
   .fromChoice importClauseIssue rfl ⟨"defer_default", by decide⟩,
   .fromChoice importClauseIssue rfl ⟨"defer_named", by decide⟩,
   .fromChoice importClauseIssue rfl ⟨"type_import", by decide⟩,
   .fromChoice importClauseIssue rfl ⟨"type_export", by decide⟩,
   .fromChoice importClauseIssue rfl ⟨"type_alias", by decide⟩,
   .fromChoice importClauseIssue rfl ⟨"string_export", by decide⟩,
   .fromChoice importClauseIssue rfl ⟨"declare", by decide⟩]

private def importClauseResult (text : String) (kind : FileKind := .ts) : Option String := do
  let .ok f := parseFile (Initial.ascii text) kind | none
  return ((f.checkWith (importClauseChecks)).map fun i => i.alternative.val).getD "pass"

example : importClauseResult "import type A,{B} from 'm'" =
    some "type_default" := by decide +kernel
example : importClauseResult "import defer A from 'm'" =
    some "defer_default" := by decide +kernel
example : importClauseResult "import defer {A} from 'm'" =
    some "defer_named" := by decide +kernel
example : importClauseResult "import defer * as M from 'm'" =
    some "pass" := by decide +kernel
example : importClauseResult "import type {type A} from 'm'" =
    some "type_import" := by decide +kernel
example : importClauseResult "import type {type as A} from 'm'" =
    some "pass" := by decide +kernel
example : importClauseResult "export type {A,type B}" =
    some "type_export" := by decide +kernel
example : importClauseResult "import type A=N.A" =
    some "type_alias" := by decide +kernel
example : importClauseResult "import type X=require('m')" =
    some "pass" := by decide +kernel
example : importClauseResult "export {'x' as y}" =
    some "string_export" := by decide +kernel
example : importClauseResult "export {x as 'y'}" =
    some "pass" := by decide +kernel
example : importClauseResult "declare import X=A.B" =
    some "declare" := by decide +kernel

end Spec.TypeScript.Full
