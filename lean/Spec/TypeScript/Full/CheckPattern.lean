import Spec.TypeScript.Full.CheckTarget

namespace Spec.TypeScript.Full

def Node.withoutParens : Node → Node
  | .mk _ .parenthesizedExpression (.child inner .nil) _ => inner.withoutParens
  | n => n

private def restBindingName (v : Visit) : Option Node := do
  guard (v.node.kind == .bindingElement && (v.node.atRole "dotDotDotToken").isSome)
  v.node.atRole "name"

private def restMembers : Node → Option (Initial.Items Node)
  | .mk _ .arrayBindingPattern (.many xs _) _
  | .mk _ .objectBindingPattern (.many xs _) _
  | .mk _ .arrayLiteralExpression (.many xs _) _
  | .mk _ .objectLiteralExpression (.many xs _) _ => some xs
  | _ => none

private def restPosition (v : Visit) : Option (Bool × Option Span) := do
  let a :: outer := v.path | none
  let xs ← restMembers a.parent
  if a.parent.kind.literalPattern then
    guard ((v.node.kind == .spreadElement || v.node.kind == .spreadAssignment) && assignmentPath outer)
  else guard (restBindingName v).isSome
  let last ← xs.values.getLast?
  let comma := if xs.trailingComma then some (Span.mk (xs.span.stop - 1) xs.span.stop) else none
  return (last.span == v.node.span, comma)

private def restNotLast (_ : CheckEnv) (v : Visit) : Option Span := do
  let name ← restBindingName v
  guard (!(← restPosition v).1)
  return name.span

private def restComma (_ : CheckEnv) (v : Visit) : Option Span := do
  let (true, comma) ← restPosition v | none
  comma

private def restRenamed (_ : CheckEnv) (v : Visit) : Option Span := do
  let name ← restBindingName v
  guard ((v.node.atRole "propertyName").isSome)
  return name.span

private def restDefault (env : CheckEnv) (v : Visit) : Option Span := do
  let name ← restBindingName v
  guard (v.node.atRole "initializer").isSome
  let .ok eq := Initial.scan env.src name.span.stop .normal env.kind.mode | none
  guard (eq.kind == .equal)
  return eq.span

private def spreadNotLast (kind : Kind) (_ : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == kind)
  guard (!(← restPosition v).1)
  return v.node.span

private def spreadDefault (_ : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == .spreadElement && (← restPosition v).1)
  let expr ← v.node.atRole "expression"
  guard expr.simpleAssignment
  return (← expr.atRole "operatorToken").span

private def objectRest (v : Visit) : Option Node := do
  guard (v.node.kind == .spreadAssignment && (restPosition v).isSome)
  v.node.atRole "expression"

private def nestedRest (_ : CheckEnv) (v : Visit) : Option Span := do
  let expr ← objectRest v
  guard expr.withoutParens.kind.literalPattern
  return expr.span

private def spreadReference (optional : Bool) (env : CheckEnv) (v : Visit) : Option Span := do
  let expr ← objectRest v
  guard (!expr.withoutParens.kind.literalPattern && !expr.simpleAssignment &&
    expr.badReference optional)
  operandSpan env expr

def patternChecks : List SyntaxCheck :=
  [⟨.rest_pattern, ⟨"last", by decide⟩, rfl, restNotLast⟩,
   ⟨.rest_pattern, ⟨"comma", by decide⟩, rfl, restComma⟩,
   ⟨.rest_pattern, ⟨"renamed", by decide⟩, rfl, restRenamed⟩,
   ⟨.rest_pattern, ⟨"initializer", by decide⟩, rfl, restDefault⟩,
   ⟨.spread_pattern, ⟨"last_array", by decide⟩, rfl, spreadNotLast .spreadElement⟩,
   ⟨.spread_pattern, ⟨"last_object", by decide⟩, rfl, spreadNotLast .spreadAssignment⟩,
   ⟨.spread_pattern, ⟨"initializer", by decide⟩, rfl, spreadDefault⟩,
   ⟨.spread_pattern, ⟨"nested", by decide⟩, rfl, nestedRest⟩,
   ⟨.spread_pattern, ⟨"target", by decide⟩, rfl, spreadReference false⟩,
   ⟨.spread_pattern, ⟨"optional", by decide⟩, rfl, spreadReference true⟩]

private def patternResult (text : String) (kind : FileKind := .ts) : Option String := do
  let .ok f := parseFile (Initial.ascii text) kind | none
  return ((f.checkWith (patternChecks)).map fun i => i.alternative.val).getD "pass"

example : patternResult "let [...x,y]=a;" =
    some "last" := by decide +kernel
example : patternResult "let [...x,]=a;" =
    some "comma" := by decide +kernel
example : patternResult "let {...p:x}=a;" =
    some "renamed" := by decide +kernel
example : patternResult "let [...x=1]=a;" =
    some "initializer" := by decide +kernel
example : patternResult "[...x,y]=a;" =
    some "last_array" := by decide +kernel
example : patternResult "({...x,y}=a);" =
    some "last_object" := by decide +kernel
example : patternResult "[...x=1]=a;" =
    some "initializer" := by decide +kernel
example : patternResult "({...{x}}=a);" =
    some "nested" := by decide +kernel
example : patternResult "({...f()}=a);" =
    some "target" := by decide +kernel
example : patternResult "({...o?.x}=a);" =
    some "optional" := by decide +kernel
example : patternResult "[...x,]=a;" =
    some "comma" := by decide +kernel
example : patternResult "({...x,}=a);" =
    some "comma" := by decide +kernel
example : patternResult "[...x,y];" =
    some "pass" := by decide +kernel
example : patternResult "({...f(),y});" =
    some "pass" := by decide +kernel

end Spec.TypeScript.Full
