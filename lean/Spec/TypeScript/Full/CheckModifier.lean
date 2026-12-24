import Spec.TypeScript.Full.ModifierPairs

namespace Spec.TypeScript.Full

def Node.ambientModule (n : Node) : Bool :=
  n.kind == .moduleDeclaration && (n.flags.globalAugmentation ||
    (n.atRole "name").any (·.kind == .stringLiteral))

private def forbiddenModifier (n parent : Node) (first : Kind) : Bool :=
  let nested := parent.kind != .sourceFile && parent.kind != .moduleBlock
  match n.kind with
  | .classStaticBlockDeclaration | .propertyAssignment | .shorthandPropertyAssignment
  | .namespaceExportDeclaration => true
  | .functionDeclaration => nested && first != .asyncKeyword
  | .classDeclaration | .constructorType => nested && first != .abstractKeyword
  | .classExpression | .interfaceDeclaration | .typeAliasDeclaration => nested
  | .variableStatement => nested && !(first == .awaitKeyword &&
      (n.atRole "declarationList").any (·.flags.declarationKind == some .awaitUsing))
  | .enumDeclaration => nested && first != .constKeyword
  | _ => false

private def modifierOwner (n parent : Node) (path : List Ancestor) (m : Node) :
    Option (Alternative .modifier_check × Span) := do
  let k := m.kind
  if k == .defaultKeyword && path.head?.any
      (fun a => a.parent.kind == .moduleDeclaration && !a.parent.ambientModule) then
    return (⟨"namespace_default", by decide⟩, m.span)
  if k == .asyncKeyword && parent.flags.ambient then
    return (⟨"async_ambient", by decide⟩, m.span)
  if n.kind == .parameter &&
      [Kind.staticKeyword, .exportKeyword, .declareKeyword, .asyncKeyword].contains k then
    return (⟨"parameter", by decide⟩, m.span)
  if k == .abstractKeyword &&
      (n.kind.accessor || n.kind == .methodDeclaration || n.kind == .propertyDeclaration) &&
      !(parent.kind == .classDeclaration && parent.hasModifier .abstractKeyword) then
    return (⟨"abstract_owner", by decide⟩, m.span)
  guard ((n.atRole "name").any (·.kind == .privateIdentifier))
  if k.visibility then return (⟨"private_visibility", by decide⟩, m.span)
  guard (k == .declareKeyword || k == .abstractKeyword)
  return (⟨"private_modifier", by decide⟩, m.span)

private def finishModifiers (n : Node) (seen : List Node) :
    Option (Alternative .modifier_check × Span) := do
  let find := fun k => seen.find? (·.kind == k)
  if n.kind == .«constructor» then
    let bad ← find .staticKeyword <|> find .overrideKeyword <|> find .asyncKeyword
    return (⟨"constructor", by decide⟩, bad.span)
  guard (![Kind.methodDeclaration, .functionDeclaration, .functionExpression,
    .arrowFunction].contains n.kind)
  return (⟨"async_owner", by decide⟩, (← find .asyncKeyword).span)

private def scanModifiers (n parent : Node) (path : List Ancestor) :
    List Node → List Node → Option (Alternative .modifier_check × Span)
  | seen, [] => finishModifiers n seen
  | seen, m :: rest =>
    modifierPair seen m <|> modifierOwner n parent path m <|>
      scanModifiers n parent path (m :: seen) rest

private def modifierCheckIssue (_ : CheckEnv) (v : Visit) :
    Option (Alternative .modifier_check × Span) := do
  let n := v.node
  guard (n.kind != .typeParameter)
  let mods ← n.itemsAt "modifiers"
  let words := mods.values.filter (·.kind != .decorator)
  let first ← words.head?
  let a :: outer := v.path | none
  if forbiddenModifier n a.parent first.kind then return (⟨"illegal", by decide⟩, first.span)
  scanModifiers n a.parent outer [] words

def modifierChecks : List SyntaxCheck :=
  [.fromChoice modifierCheckIssue rfl ⟨"illegal", by decide⟩,
   .fromChoice modifierCheckIssue rfl ⟨"duplicate", by decide⟩,
   .fromChoice modifierCheckIssue rfl ⟨"visibility", by decide⟩,
   .fromChoice modifierCheckIssue rfl ⟨"order", by decide⟩,
   .fromChoice modifierCheckIssue rfl ⟨"conflict", by decide⟩,
   .fromChoice modifierCheckIssue rfl ⟨"namespace_default", by decide⟩,
   .fromChoice modifierCheckIssue rfl ⟨"abstract_owner", by decide⟩,
   .fromChoice modifierCheckIssue rfl ⟨"private_visibility", by decide⟩,
   .fromChoice modifierCheckIssue rfl ⟨"private_modifier", by decide⟩,
   .fromChoice modifierCheckIssue rfl ⟨"async_owner", by decide⟩,
   .fromChoice modifierCheckIssue rfl ⟨"async_ambient", by decide⟩,
   .fromChoice modifierCheckIssue rfl ⟨"constructor", by decide⟩,
   .fromChoice modifierCheckIssue rfl ⟨"parameter", by decide⟩]

private def modifierResult (text : String) (kind : FileKind := .ts) : Option String := do
  let .ok f := parseFile (Initial.ascii text) kind | none
  return ((f.checkWith (modifierChecks)).map fun i => i.alternative.val).getD "pass"

example : modifierResult "function f(){export const x=1}" =
    some "illegal" := by decide +kernel
example : modifierResult "class C{readonly readonly x:T}" =
    some "duplicate" := by decide +kernel
example : modifierResult "class C{public private x:T}" =
    some "visibility" := by decide +kernel
example : modifierResult "class C{static public x:T}" =
    some "order" := by decide +kernel
example : modifierResult "abstract class C{static abstract x:T}" =
    some "conflict" := by decide +kernel
example : modifierResult "namespace N{export default class C{}}" =
    some "namespace_default" := by decide +kernel
example : modifierResult "class C{abstract f():T}" =
    some "abstract_owner" := by decide +kernel
example : modifierResult "class C{public #x:T}" =
    some "private_visibility" := by decide +kernel
example : modifierResult "class C{declare #x:T}" =
    some "private_modifier" := by decide +kernel
example : modifierResult "class C{async x:T}" =
    some "async_owner" := by decide +kernel
example : modifierResult "declare class C{async f():T}" =
    some "async_ambient" := by decide +kernel
example : modifierResult "class C{static constructor(){}}" =
    some "constructor" := by decide +kernel
example : modifierResult "function f(static x:T){}" =
    some "parameter" := by decide +kernel
example : modifierResult "class C{public static readonly x:T}" =
    some "pass" := by decide +kernel
example : modifierResult "abstract class C{protected abstract f():T}" =
    some "pass" := by decide +kernel

end Spec.TypeScript.Full
