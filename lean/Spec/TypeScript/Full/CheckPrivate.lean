import Spec.TypeScript.Full.CheckAccessor

namespace Spec.TypeScript.Full

private def privateMemberKey (src : Source) (member : Node) : Option (List Nat × Span) := do
  guard (member.kind == .propertyDeclaration || member.kind == .methodDeclaration ||
    member.kind.accessor)
  let name ← member.atRole "name"
  guard (name.kind == .privateIdentifier)
  let key ← replayName src (name.span.start + 1) name.span.stop
  return (key, name.span)

private def compatiblePrivate (a b : Kind) : Bool :=
  (a == .methodDeclaration && b == .methodDeclaration) || (a.accessor && b.accessor && a != b)

private def privateCollision (src : Source) :
    List (List Nat × Bool × Kind) → List Node → Option (Alternative .class_private × Span)
  | _, [] => none
  | seen, member :: rest =>
    match privateMemberKey src member with
    | none => privateCollision src seen rest
    | some (key, span) =>
      let isStatic := member.hasModifier .staticKeyword
      let conflict := seen.find? fun (name, priorStatic, priorKind) =>
        name == key && (priorStatic != isStatic || !compatiblePrivate priorKind member.kind)
      match conflict with
      | some (_, priorStatic, _) =>
        if priorStatic != isStatic then some (⟨"static_instance", by decide⟩, span)
        else some (⟨"duplicate", by decide⟩, span)
      | none => privateCollision src ((key, isStatic, member.kind) :: seen) rest

private def privateIssue (env : CheckEnv) (v : Visit) :
    Option (Alternative .class_private × Span) := do
  guard v.node.kind.classLike
  privateCollision env.src [] (v.node.childrenAt "members")

def privateChecks : List SyntaxCheck :=
  [.fromChoice privateIssue rfl ⟨"static_instance", by decide⟩,
   .fromChoice privateIssue rfl ⟨"duplicate", by decide⟩]

private def privateResult (text : String) : Option (Option (String × Span)) := do
  let .ok file := parseFile (Initial.ascii text) .ts | none
  return (file.checkWith privateChecks).map fun i => (i.alternative.val, i.span)

example : privateResult "class C{#x;static #x;}" =
    some (some ("static_instance", ⟨18, 20⟩)) := by decide +kernel
example : privateResult "(class{get #x(){}static set #x(v){}});" =
    some (some ("static_instance", ⟨28, 30⟩)) := by decide +kernel
example : privateResult "class C{#x;#\\u0078;}" =
    some (some ("duplicate", ⟨11, 18⟩)) := by decide +kernel
example : privateResult "class C{#x;#x(){}}" =
    some (some ("duplicate", ⟨11, 13⟩)) := by decide +kernel
example : privateResult "class C{get #x(){}set #x(v){}get #x(){}}" =
    some (some ("duplicate", ⟨33, 35⟩)) := by decide +kernel
example : privateResult "class C{get #x(){return 1}set #x(v){}}" = some none := by decide +kernel
example : privateResult "class C{#m():void;#m(){}}" = some none := by decide +kernel
example : privateResult "class C{#x;y=class{#x;}}" = some none := by decide +kernel

end Spec.TypeScript.Full
