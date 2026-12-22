import Spec.TypeScript.Full.CheckAmbientModule

namespace Spec.TypeScript.Full

private def importTarget (src : Source) : Node → Bool
  | .mk _ .importKeyword _ _ => true
  | .mk _ .metaProperty (.token .kwImport _ (.child name .nil)) _ =>
    name.identifierIs src "defer"
  | _ => false

private def importArgumentIssue (env : CheckEnv) (v : Visit) :
    Option (Alternative .import_argument × Span) := do
  let n := v.node
  if n.kind == .importType then
    let arg ← n.atRole "argument"
    guard (arg.kind != .literalType || !(arg.atRole "literal").any (·.kind == .stringLiteral))
    return (⟨"type", by decide⟩, arg.span)
  if n.kind == .callExpression then
    guard ((n.atRole "expression").any (importTarget env.src))
    if (n.itemsAt "typeArguments").isSome then return (⟨"call_type", by decide⟩, n.span)
    let args := n.childrenAt "arguments"
    if args.isEmpty || args.length > 2 then return (⟨"arity", by decide⟩, n.span)
    let spread ← args.find? (·.kind == .spreadElement)
    return (⟨"spread", by decide⟩, spread.span)
  let spec ← n.externalSpecifier
  guard (spec.kind != .stringLiteral)
  guard ([Kind.sourceFile, .moduleBlock, .moduleDeclaration].contains (← v.path.head?).parent.kind)
  return (⟨"module", by decide⟩, ← operandSpan env spec)

def importArgumentChecks : List SyntaxCheck :=
  [.fromChoice importArgumentIssue rfl ⟨"module", by decide⟩,
   .fromChoice importArgumentIssue rfl ⟨"type", by decide⟩,
   .fromChoice importArgumentIssue rfl ⟨"call_type", by decide⟩,
   .fromChoice importArgumentIssue rfl ⟨"arity", by decide⟩,
   .fromChoice importArgumentIssue rfl ⟨"spread", by decide⟩]

private def importArgumentResult (text : String) : Option (String × Span) := do
  let .ok file := parseFile (Initial.ascii text) .ts | none
  let some i := file.checkWith importArgumentChecks | return ("pass", ⟨0, 0⟩)
  return (i.alternative.val, i.span)

example : importArgumentResult "import x from source;" =
    some ("module", ⟨14, 20⟩) := by decide +kernel
example : importArgumentResult "export * from f();" =
    some ("module", ⟨14, 17⟩) := by decide +kernel
example : importArgumentResult "import X=require(m);" =
    some ("module", ⟨17, 18⟩) := by decide +kernel
example : importArgumentResult "type X=import(T)" =
    some ("type", ⟨14, 15⟩) := by decide +kernel
example : importArgumentResult "type X=import(`m`)" =
    some ("type", ⟨14, 17⟩) := by decide +kernel
example : importArgumentResult "import<T>('m')" =
    some ("call_type", ⟨0, 14⟩) := by decide +kernel
example : importArgumentResult "import.defer<>()" =
    some ("call_type", ⟨0, 16⟩) := by decide +kernel
example : importArgumentResult "import()" = some ("arity", ⟨0, 8⟩) := by decide +kernel
example : importArgumentResult "import(a,b,c)" = some ("arity", ⟨0, 13⟩) := by decide +kernel
example : importArgumentResult "import(...xs)" = some ("spread", ⟨7, 12⟩) := by decide +kernel
example : importArgumentResult "import.defer(m,...opts)" =
    some ("spread", ⟨15, 22⟩) := by decide +kernel
example : importArgumentResult "import X=require('m');" = some ("pass", ⟨0, 0⟩) := by decide +kernel
example : importArgumentResult "type X=import('m').T" = some ("pass", ⟨0, 0⟩) := by decide +kernel
example : importArgumentResult "import(x,{},)" = some ("pass", ⟨0, 0⟩) := by decide +kernel
example : importArgumentResult "import.defer(m)" = some ("pass", ⟨0, 0⟩) := by decide +kernel
example : importArgumentResult "obj.import(...x)" = some ("pass", ⟨0, 0⟩) := by decide +kernel

end Spec.TypeScript.Full
