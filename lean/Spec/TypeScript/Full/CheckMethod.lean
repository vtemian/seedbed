import Spec.TypeScript.Full.CheckAccessor

namespace Spec.TypeScript.Full

private def objectMethodIssue (src : Source) (n : Node) :
    Option (Alternative .method_check × Span) := do
  if let first :: rest := n.childrenAt "modifiers" then
    if first.kind != .asyncKeyword || !rest.isEmpty then
      return (⟨"object_modifiers", by decide⟩, first.span)
  if let some q := n.atRole "questionToken" then
    return (⟨"optional", by decide⟩, q.span)
  if let some bang := n.atRole "exclamationToken" then
    return (⟨"definite", by decide⟩, bang.span)
  guard (!(n.hasRole "body"))
  return (⟨"missing_body", by decide⟩, ← n.finalCharacter src)

private def methodIssue (env : CheckEnv) (v : Visit) :
    Option (Alternative .method_check × Span) := do
  let n := v.node
  guard (n.kind == .methodDeclaration)
  let owner := (← v.path.head?).parent.kind
  if owner == .objectLiteralExpression then
    objectMethodIssue env.src n
  else
    guard owner.classLike
    let name ← n.atRole "name"
    if n.hasRole "asteriskToken" && name.identifierIs env.src "constructor" then
      return (⟨"generator_name", by decide⟩, name.span)
    guard (n.hasModifier .abstractKeyword && n.hasRole "body")
    return (⟨"abstract_body", by decide⟩, name.span)

private def generatorIssue (env : CheckEnv) (v : Visit) :
    Option (Alternative .generator_check × Span) := do
  let n := v.node
  guard ([Kind.functionDeclaration, .functionExpression, .methodDeclaration].contains n.kind)
  let star ← n.atRole "asteriskToken"
  if v.path.head?.any (·.parent.kind == .objectLiteralExpression) then
    guard (n.kind != .methodDeclaration || (objectMethodIssue env.src n).isNone)
  if n.flags.ambient then return (⟨"ambient", by decide⟩, star.span)
  guard (!(n.hasRole "body"))
  return (⟨"missing_body", by decide⟩, star.span)

def methodChecks : List SyntaxCheck :=
  [.fromChoice methodIssue rfl ⟨"object_modifiers", by decide⟩,
   .fromChoice methodIssue rfl ⟨"optional", by decide⟩,
   .fromChoice methodIssue rfl ⟨"definite", by decide⟩,
   .fromChoice methodIssue rfl ⟨"missing_body", by decide⟩,
   .fromChoice methodIssue rfl ⟨"abstract_body", by decide⟩,
   .fromChoice methodIssue rfl ⟨"generator_name", by decide⟩,
   .fromChoice generatorIssue rfl ⟨"ambient", by decide⟩,
   .fromChoice generatorIssue rfl ⟨"missing_body", by decide⟩]

private def methodResult (text : String) : Option (Option (Rule × String × Span)) := do
  let .ok file := parseFile (Initial.ascii text) .ts | none
  return (file.checkWith methodChecks).map fun i => (i.rule, i.alternative.val, i.span)

example : methodResult "({static f(){}});" =
    some (some (.method_check, "object_modifiers", ⟨2, 8⟩)) := by decide +kernel
example : methodResult "({f?(){}});" =
    some (some (.method_check, "optional", ⟨3, 4⟩)) := by decide +kernel
example : methodResult "({f!(){}});" =
    some (some (.method_check, "definite", ⟨3, 4⟩)) := by decide +kernel
example : methodResult "({f()});" =
    some (some (.method_check, "missing_body", ⟨4, 5⟩)) := by decide +kernel
example : methodResult "({*f();});" =
    some (some (.method_check, "missing_body", ⟨6, 7⟩)) := by decide +kernel
example : methodResult "abstract class C{abstract f(){}}" =
    some (some (.method_check, "abstract_body", ⟨26, 27⟩)) := by decide +kernel
example : methodResult "class C{*constructor(){}}" =
    some (some (.method_check, "generator_name", ⟨9, 20⟩)) := by decide +kernel
example : methodResult "declare function* f();" =
    some (some (.generator_check, "ambient", ⟨16, 17⟩)) := by decide +kernel
example : methodResult "class C{*g();}" =
    some (some (.generator_check, "missing_body", ⟨8, 9⟩)) := by decide +kernel
example : methodResult "({async *f(){}});" = some none := by decide +kernel
example : methodResult "({*constructor(){}});" = some none := by decide +kernel
example : methodResult "abstract class C{abstract f?();}" = some none := by decide +kernel

end Spec.TypeScript.Full
