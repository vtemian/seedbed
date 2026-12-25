import Spec.TypeScript.Full.CheckClassPair

namespace Spec.TypeScript.Full

def overloadSpan (env : CheckEnv) (n : Node) : Option Span := do
  if let some name := n.atRole "name" then return name.span
  let start := ((n.itemsAt "modifiers").map fun xs => xs.span.stop).getD n.span.start
  let .ok t := Initial.scan env.src start .normal env.kind.mode | none
  return ⟨n.span.start, t.span.stop⟩

def sameName (src : Source) (a b : Node) : Bool :=
  if a.kind != b.kind then false
  else if a.kind == .«constructor» then true
  else (a.memberKey src).any fun key => b.memberKey src == some key

def Node.exporting (n : Node) : Bool :=
  n.kind == .exportDeclaration || n.kind == .exportAssignment

def exportContext (a : Ancestor) (outer : Option Ancestor) : Bool :=
  a.role == "statements" &&
    (a.parent.kind == .sourceFile ||
      (a.parent.kind == .moduleBlock && !(outer.any (·.parent.flags.globalAugmentation)))) &&
    !((a.parent.childrenAt a.role).any Node.exporting)

def Node.exportedIn (n : Node) (implicit : Bool) : Bool :=
  n.hasModifier .exportKeyword ||
    (implicit && n.flags.ambient && !(n.hasModifier .declareKeyword))

def agreementIssue (implicit : Bool) (n canonical : Node) :
    Option (Alternative .overload_check) := do
  if n.exportedIn implicit != canonical.exportedIn implicit then
    return ⟨"export", by decide⟩
  if n.flags.ambient != canonical.flags.ambient then return ⟨"ambient", by decide⟩
  if n.accessLevel != canonical.accessLevel then return ⟨"visibility", by decide⟩
  if n.hasModifier .abstractKeyword != canonical.hasModifier .abstractKeyword then
    return ⟨"abstract", by decide⟩
  guard (n.hasRole "questionToken" != canonical.hasRole "questionToken")
  return ⟨"optional", by decide⟩

def expectedImplementation (env : CheckEnv) (n : Node) (after : List Node)
    (hasLater : Bool) : Option (Alternative .overload_check × Span) := do
  let isAbstract := n.hasModifier .abstractKeyword
  guard (!n.flags.ambient && !(n.hasRole "body") &&
    (hasLater || (!isAbstract && !(n.hasRole "questionToken"))))
  if let some next := after.head? then
    if next.kind == n.kind then
      if sameName env.src n next then
        guard (n.hasModifier .staticKeyword != next.hasModifier .staticKeyword)
        return (⟨"static", by decide⟩, ← overloadSpan env next)
      if next.hasRole "body" then
        guard (next.memberKey env.src).isSome
        return (⟨"name", by decide⟩, ← overloadSpan env next)
  let span ← overloadSpan env n
  if n.kind == .«constructor» then return (⟨"constructor", by decide⟩, span)
  if isAbstract then return (⟨"consecutive", by decide⟩, span)
  return (⟨"missing", by decide⟩, span)

def overloadIssue (env : CheckEnv) (v : Visit) :
    Option (Alternative .overload_check × Span) := do
  let n := v.node
  guard ([Kind.functionDeclaration, .methodDeclaration, .methodSignature, .«constructor»].contains n.kind)
  let a ← v.path.head?
  guard (a.role == "statements" || a.role == "members")
  let siblings := a.parent.childrenAt a.role
  let same := fun m => sameName env.src n m &&
    n.hasModifier .staticKeyword == m.hasModifier .staticKeyword
  let group := siblings.filter same
  let first ← group.head?
  let bodies := group.filter (·.hasRole "body")
  if bodies.length > 1 then
    let span ← overloadSpan env n
    if n.kind == .«constructor» then return (⟨"multiple_constructors", by decide⟩, span)
    return (⟨"multiple_functions", by decide⟩, span)
  let implicit := n.flags.ambient && exportContext a (v.path.drop 1).head?
  if let some issue := agreementIssue implicit n (bodies.head?.getD first) then
    return (issue, ← overloadSpan env n)
  guard (n.kind != .methodSignature)
  let after := siblings.dropWhile (·.span.start ≤ n.span.start)
  expectedImplementation env n after (after.any same)

def overloadChecks : List SyntaxCheck :=
  [.fromChoice overloadIssue rfl ⟨"visibility", by decide⟩,
   .fromChoice overloadIssue rfl ⟨"optional", by decide⟩,
   .fromChoice overloadIssue rfl ⟨"abstract", by decide⟩,
   .fromChoice overloadIssue rfl ⟨"static", by decide⟩,
   .fromChoice overloadIssue rfl ⟨"name", by decide⟩,
   .fromChoice overloadIssue rfl ⟨"constructor", by decide⟩,
   .fromChoice overloadIssue rfl ⟨"missing", by decide⟩,
   .fromChoice overloadIssue rfl ⟨"consecutive", by decide⟩,
   .fromChoice overloadIssue rfl ⟨"multiple_constructors", by decide⟩,
   .fromChoice overloadIssue rfl ⟨"multiple_functions", by decide⟩,
   .fromChoice overloadIssue rfl ⟨"export", by decide⟩,
   .fromChoice overloadIssue rfl ⟨"ambient", by decide⟩]

private def overloadResult (text : String) (kind : FileKind := .ts) : Option String := do
  let .ok f := parseFile (Initial.ascii text) kind | none
  return ((f.checkWith (overloadChecks)).map fun i => i.alternative.val).getD "pass"

example : overloadResult "class C{private m();m(){}}" =
    some "visibility" := by decide +kernel
example : overloadResult "class C{m?();m(){}}" =
    some "optional" := by decide +kernel
example : overloadResult "abstract class C{abstract m();m(){}}" =
    some "abstract" := by decide +kernel
example : overloadResult "class C{static m();m(){}}" =
    some "static" := by decide +kernel
example : overloadResult "function f();function g(){}" =
    some "name" := by decide +kernel
example : overloadResult "class C{constructor();}" =
    some "constructor" := by decide +kernel
example : overloadResult "class C{f();[x](){}}" =
    some "pass" := by decide +kernel
example : overloadResult "function f();" =
    some "missing" := by decide +kernel
example : overloadResult "abstract class C{abstract m();x:T;abstract m(y:T);}" =
    some "consecutive" := by decide +kernel
example : overloadResult "class C{constructor(){}constructor(){}}" =
    some "multiple_constructors" := by decide +kernel
example : overloadResult "function f(){}function f(){}" =
    some "multiple_functions" := by decide +kernel
example : overloadResult "export function f();function f(){}" =
    some "export" := by decide +kernel
example : overloadResult "declare namespace M{function f();export function f();function f();}" =
    some "pass" := by decide +kernel
example : overloadResult "declare namespace M{function f();export function f();export{};}" =
    some "export" := by decide +kernel
example : overloadResult "export{};declare global{function f();export function f();}" =
    some "export" := by decide +kernel
example : overloadResult "namespace M{function f();export function f(){}}" =
    some "export" := by decide +kernel
example : overloadResult "declare function f();export function f();" .dts =
    some "export" := by decide +kernel
example : overloadResult "function f();export function f();" .dts =
    some "pass" := by decide +kernel
example : overloadResult "declare function f();function f(){}" =
    some "ambient" := by decide +kernel
example : overloadResult "class C{f();f(){}static f(){}}" =
    some "pass" := by decide +kernel
example : overloadResult "declare function f();" =
    some "pass" := by decide +kernel
example : overloadResult "class C{m?();}" =
    some "pass" := by decide +kernel

end Spec.TypeScript.Full
