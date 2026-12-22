import Spec.TypeScript.Full.CheckSuite

namespace Spec.TypeScript.Full

private def secondDefault (env : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == .caseBlock)
  let clauses := (v.node.childrenAt "clauses").filter (·.kind == .defaultClause)
  let clause ← clauses[1]?
  let .ok word := Initial.scan env.src clause.span.start .normal env.kind.mode | none
  guard (word.kind == .kwDefault)
  let .ok colon := Initial.scan env.src word.span.stop .normal env.kind.mode | none
  guard (colon.kind == .colon)
  return ⟨word.span.start, colon.span.stop⟩

private def throwLineBreak (_ : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == .throwStatement && !v.node.flags.ambient)
  let expr ← v.node.atRole "expression"
  guard (expr.kind == .identifier && expr.span.start == expr.span.stop)
  return expr.span

private def returnIn (container : Option Kind) (env : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == .returnStatement && !v.node.flags.ambient)
  let boundary := v.path.find? (·.parent.kind.jumpBoundary)
  guard (boundary.map (·.parent.kind) == container)
  guard (container != some .setAccessor || (v.node.atRole "expression").isSome)
  let .ok word := Initial.scan env.src v.node.span.start .normal env.kind.mode | none
  guard (word.kind == .kwReturn)
  return word.span

def abruptChecks : List SyntaxCheck :=
  [⟨.switch, ⟨"duplicate_default", by decide⟩, rfl, secondDefault⟩,
   ⟨.throw, ⟨"line_break", by decide⟩, rfl, throwLineBreak⟩,
   ⟨.control_flow, ⟨"return_outside", by decide⟩, rfl, returnIn none⟩,
   ⟨.control_flow, ⟨"static_return", by decide⟩, rfl, returnIn (some .classStaticBlockDeclaration)⟩,
   ⟨.control_flow, ⟨"setter_value", by decide⟩, rfl, returnIn (some .setAccessor)⟩]

private def abruptResult (text : String) : Option (Option (String × Span)) :=
  match parseFile (Initial.ascii text) .ts with
  | .error _ => none
  | .ok file => some ((file.checkWith abruptChecks).map fun i => (i.alternative.val, i.span))

example : abruptResult "switch(x){default:default /*x*/ : y;}" =
    some (some ("duplicate_default", ⟨18, 33⟩)) := by decide +kernel

example : abruptResult "switch(x){default:case 0:}" = some none := by decide +kernel

example : abruptResult "throw\nx;" = some (some ("line_break", ⟨5, 5⟩)) := by decide +kernel

example : abruptResult "throw x;" = some none := by decide +kernel

example : abruptResult "return x;" = some (some ("return_outside", ⟨0, 6⟩)) := by decide +kernel

example : abruptResult "class C{static{return;}}" =
    some (some ("static_return", ⟨15, 21⟩)) := by decide +kernel

example : abruptResult "class C{set x(v){return v;}}" =
    some (some ("setter_value", ⟨17, 23⟩)) := by decide +kernel

example : abruptResult "class C{set x(v){return;}}" = some none := by decide +kernel

example : abruptResult "class C{static{function f(){return 1;}}}" = some none := by decide +kernel

end Spec.TypeScript.Full
