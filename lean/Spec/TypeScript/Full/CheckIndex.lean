import Spec.TypeScript.Full.CheckAccessor

namespace Spec.TypeScript.Full

private def indexModifier (v : Visit) : Option Node :=
  let inClass := v.path.head?.any (·.parent.kind.classLike)
  (v.node.childrenAt "modifiers").find? fun m =>
    m.kind != .readonlyKeyword && !(inClass && m.kind == .staticKeyword)

private def indexComma (_ : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == .indexSignature && (indexModifier v).isNone)
  let xs ← v.node.itemsAt "parameters"
  guard (xs.values.length == 1 && xs.trailingComma)
  return ⟨xs.span.stop - 1, xs.span.stop⟩

private def indexIssue (_ : CheckEnv) (v : Visit) : Option (Alternative .index_check × Span) := do
  let n := v.node
  guard (n.kind == .indexSignature)
  if let some m := indexModifier v then
    guard (m.kind != .decorator)
    return (⟨"modifier", by decide⟩, m.span)
  let xs ← n.itemsAt "parameters"
  let some p := xs.values.head? | return (⟨"arity", by decide⟩, n.span)
  let name ← p.atRole "name"
  if xs.values.length != 1 then return (⟨"arity", by decide⟩, name.span)
  if let some dots := p.atRole "dotDotDotToken" then
    return (⟨"rest", by decide⟩, dots.span)
  if (p.childrenAt "modifiers").any (·.kind != .decorator) then
    return (⟨"parameter_modifier", by decide⟩, name.span)
  if let some q := p.atRole "questionToken" then
    return (⟨"optional", by decide⟩, q.span)
  if p.hasRole "initializer" then return (⟨"initializer", by decide⟩, name.span)
  if !(p.hasRole "type") then return (⟨"untyped", by decide⟩, name.span)
  guard (!(n.hasRole "type"))
  return (⟨"result", by decide⟩, n.span)

def indexChecks : List SyntaxCheck :=
  [.fromChoice indexIssue rfl ⟨"modifier", by decide⟩,
   .fromChoice indexIssue rfl ⟨"arity", by decide⟩,
   ⟨.index_check, ⟨"trailing_comma", by decide⟩, rfl, indexComma⟩,
   .fromChoice indexIssue rfl ⟨"rest", by decide⟩,
   .fromChoice indexIssue rfl ⟨"parameter_modifier", by decide⟩,
   .fromChoice indexIssue rfl ⟨"optional", by decide⟩,
   .fromChoice indexIssue rfl ⟨"initializer", by decide⟩,
   .fromChoice indexIssue rfl ⟨"untyped", by decide⟩,
   .fromChoice indexIssue rfl ⟨"result", by decide⟩]

private def indexResult (text : String) : Option (String × Span) := do
  let .ok file := parseFile (Initial.ascii text) .ts | none
  let some i := file.checkWith indexChecks | return ("pass", ⟨0, 0⟩)
  return (i.alternative.val, i.span)

example : indexResult "type X={static [k:string]:T}" =
    some ("modifier", ⟨8, 14⟩) := by decide +kernel
example : indexResult "type X={[]:T;}" = some ("arity", ⟨8, 13⟩) := by decide +kernel
example : indexResult "type X={[a:string,b:number]:T}" =
    some ("arity", ⟨9, 10⟩) := by decide +kernel
example : indexResult "type X={[k:string,]:T}" =
    some ("trailing_comma", ⟨17, 18⟩) := by decide +kernel
example : indexResult "type X={[...k:string]:T}" =
    some ("rest", ⟨9, 12⟩) := by decide +kernel
example : indexResult "type X={[public k:string]:T}" =
    some ("parameter_modifier", ⟨16, 17⟩) := by decide +kernel
example : indexResult "type X={[k?:string]:T}" =
    some ("optional", ⟨10, 11⟩) := by decide +kernel
example : indexResult "type X={[k:string=x]:T}" =
    some ("initializer", ⟨9, 10⟩) := by decide +kernel
example : indexResult "type X={[k,]:T}" = some ("untyped", ⟨9, 10⟩) := by decide +kernel
example : (match parseFile (Initial.ascii "type X={[k,]:T}") .ts with
    | .ok f => (candidates indexChecks f.env f.tree).map (fun i => (i.alternative.val, i.span))
    | .error _ => []) = [("trailing_comma", ⟨10, 11⟩), ("untyped", ⟨9, 10⟩)] := by decide +kernel
example : indexResult "type X={[k:string]}" = some ("result", ⟨8, 18⟩) := by decide +kernel
example : indexResult "class C{static [k:string]:T}" = some ("pass", ⟨0, 0⟩) := by decide +kernel
example : indexResult "type X={readonly [k:number]:T}" = some ("pass", ⟨0, 0⟩) := by decide +kernel
example : indexResult "type X={[k]:T}" = some ("pass", ⟨0, 0⟩) := by decide +kernel

end Spec.TypeScript.Full
