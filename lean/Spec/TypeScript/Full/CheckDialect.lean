import Spec.TypeScript.Full.CheckSuite

namespace Spec.TypeScript.Full

private def jsxNameKey (src : Source) (name : Node) : Source :=
  match name with
  | .mk _ .jsxNamespacedName (.child ns (.child localName .nil)) _ =>
    ns.span.bytes src ++ 58 :: localName.span.bytes src
  | _ => name.span.bytes src

private def attributeProblem (src : Source) : List Source → List Node → Option (Bool × Span)
  | _, [] => none
  | seen, attr :: rest =>
    match attr with
    | .mk _ .jsxAttribute (.child name (.optional value .nil)) _ =>
      let key := jsxNameKey src name
      if seen.contains key then some (true, name.span)
      else
        match value with
        | some (.mk span .jsxExpression (.optional _ (.optional none .nil)) _) => some (false, span)
        | _ => attributeProblem src (key :: seen) rest
    | _ => attributeProblem src seen rest

private def attributeCheck (duplicate : Bool) (env : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == .jsxAttributes)
  let (repeated, span) ← attributeProblem env.src [] (v.node.childrenAt "properties")
  guard (repeated == duplicate)
  return span

private def jsxComma (_ : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == .jsxExpression)
  let expr ← v.node.atRole "expression"
  guard (expr.kind == .binaryExpression && (expr.atRole "operatorToken").any (·.kind == .commaToken))
  return expr.span

private def forbiddenAssertion (env : CheckEnv) (v : Visit) : Option Span := do
  guard (env.kind.restrictAngles && v.node.kind == .typeAssertionExpression)
  return v.node.span

private def ambiguousHead (env : CheckEnv) (v : Visit) : Option Span := do
  guard env.kind.restrictAngles
  let .mk _ .arrowFunction (.optionalMany _ (.optionalMany (some params) _)) _ := v.node | none
  let [param] := params.values | none
  guard (!params.trailingComma && (param.atRole "constraint").isNone)
  return param.span

def dialectChecks : List SyntaxCheck :=
  [⟨.duplicate_jsx_attribute, ⟨"repeated_name", by decide⟩, rfl, attributeCheck true⟩,
   ⟨.jsx_check, ⟨"empty_attribute", by decide⟩, rfl, attributeCheck false⟩,
   ⟨.jsx_check, ⟨"comma_expression", by decide⟩, rfl, jsxComma⟩,
   ⟨.angle_check, ⟨"assertion", by decide⟩, rfl, forbiddenAssertion⟩,
   ⟨.angle_check, ⟨"arrow", by decide⟩, rfl, ambiguousHead⟩]

private def dialectResult (text : String) (kind : FileKind := .ts) : Option String := do
  let .ok f := parseFile (Initial.ascii text) kind | none
  return ((f.checkWith (dialectChecks)).map fun i => i.alternative.val).getD "pass"

example : dialectResult "<A a {...x} a/>;" .tsx =
    some "repeated_name" := by decide +kernel
example : dialectResult "<A p={}/>;" .tsx =
    some "empty_attribute" := by decide +kernel
example : dialectResult "<A>{}</A>;" .tsx =
    some "pass" := by decide +kernel
example : dialectResult "<A>{x,y}</A>;" .tsx =
    some "comma_expression" := by decide +kernel
example : dialectResult "<A p={(x,y)}/>;" .tsx =
    some "pass" := by decide +kernel
example : dialectResult "<T>x;" .mts =
    some "assertion" := by decide +kernel
example : dialectResult "<T>x;" =
    some "pass" := by decide +kernel
example : dialectResult "<T>(x:T)=>x;" .cts =
    some "arrow" := by decide +kernel
example : dialectResult "<T,>(x:T)=>x;" .cts =
    some "pass" := by decide +kernel

end Spec.TypeScript.Full
