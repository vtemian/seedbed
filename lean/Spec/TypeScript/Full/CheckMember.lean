import Spec.TypeScript.Full.CheckAccessor

namespace Spec.TypeScript.Full

private def constantSpan (env : CheckEnv) (owner : Node) : Option Span := do
  if let some name := owner.atRole "name" then return name.span
  guard (owner.kind == .«constructor»)
  let mods ← owner.itemsAt "modifiers"
  let .ok t := Initial.scan env.src mods.span.stop .normal env.kind.mode | none
  return ⟨owner.span.start, t.span.stop⟩

private def memberModifierIssue (env : CheckEnv) (v : Visit) :
    Option (Alternative .member_modifier × Span) := do
  let a :: b :: _ := v.path | none
  let m := v.node
  guard (a.role == "modifiers" && m.kind != .decorator)
  let k := a.parent.kind
  let parent := b.parent.kind
  guard (![Kind.typeParameter, .indexSignature, .classStaticBlockDeclaration,
    .propertyAssignment, .shorthandPropertyAssignment, .namespaceExportDeclaration].contains k)
  if (k == .propertySignature || k == .methodSignature) && m.kind != .readonlyKeyword then
    return (⟨"type_member", by decide⟩, m.span)
  match m.kind with
  | .constKeyword =>
    guard parent.classLike
    return (⟨"constant", by decide⟩, ← constantSpan env a.parent)
  | .readonlyKeyword =>
    guard (k != .propertyDeclaration && k != .propertySignature && k != .parameter)
    return (⟨"readonly", by decide⟩, m.span)
  | .accessorKeyword =>
    guard (k != .propertyDeclaration)
    return (⟨"accessor", by decide⟩, m.span)
  | .abstractKeyword =>
    guard (![Kind.classDeclaration, .constructorType, .methodDeclaration,
      .propertyDeclaration, .getAccessor, .setAccessor].contains k)
    return (⟨"abstract", by decide⟩, m.span)
  | .exportKeyword | .declareKeyword =>
    guard (parent.classLike && (m.kind == .exportKeyword || k != .propertyDeclaration))
    return (⟨"class_member", by decide⟩, m.span)
  | .staticKeyword | .publicKeyword | .privateKeyword | .protectedKeyword =>
    guard (parent == .sourceFile || parent == .moduleBlock)
    return (⟨"module_member", by decide⟩, m.span)
  | _ => none

def memberChecks : List SyntaxCheck :=
  [.fromChoice memberModifierIssue rfl ⟨"constant", by decide⟩,
   .fromChoice memberModifierIssue rfl ⟨"readonly", by decide⟩,
   .fromChoice memberModifierIssue rfl ⟨"accessor", by decide⟩,
   .fromChoice memberModifierIssue rfl ⟨"abstract", by decide⟩,
   .fromChoice memberModifierIssue rfl ⟨"type_member", by decide⟩,
   .fromChoice memberModifierIssue rfl ⟨"class_member", by decide⟩,
   .fromChoice memberModifierIssue rfl ⟨"module_member", by decide⟩]

private def memberModifierResult (text : String) : Option (Option (String × Span)) := do
  let .ok file := parseFile (Initial.ascii text) .ts | none
  return (file.checkWith memberChecks).map fun i => (i.alternative.val, i.span)

example : memberModifierResult "class C{const x:T}" =
    some (some ("constant", ⟨14, 15⟩)) := by decide +kernel
example : memberModifierResult "class C{readonly f(){}}" =
    some (some ("readonly", ⟨8, 16⟩)) := by decide +kernel
example : memberModifierResult "class C{accessor f(){}}" =
    some (some ("accessor", ⟨8, 16⟩)) := by decide +kernel
example : memberModifierResult "abstract function f(){}" =
    some (some ("abstract", ⟨0, 8⟩)) := by decide +kernel
example : memberModifierResult "type T={public x:T}" =
    some (some ("type_member", ⟨8, 14⟩)) := by decide +kernel
example : memberModifierResult "class C{export x:T}" =
    some (some ("class_member", ⟨8, 14⟩)) := by decide +kernel
example : memberModifierResult "class C{declare f():T}" =
    some (some ("class_member", ⟨8, 15⟩)) := by decide +kernel
example : memberModifierResult "public class C{}" =
    some (some ("module_member", ⟨0, 6⟩)) := by decide +kernel
example : memberModifierResult "export declare class C{readonly x:T}" = some none := by decide +kernel
example : memberModifierResult "class C{declare x:T;accessor y:T;}" = some none := by decide +kernel
example : memberModifierResult "interface I{readonly x:T}" = some none := by decide +kernel
example : memberModifierResult "function f<const T>(){}" = some none := by decide +kernel

end Spec.TypeScript.Full
