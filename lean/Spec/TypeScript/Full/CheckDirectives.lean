import Spec.TypeScript.Full.CheckSuite
import Spec.TypeScript.Lexical.LiteralProjection

namespace Spec.TypeScript.Full

private def strictText (src : Source) (cooked : Bool) (span : Span) : Bool :=
  if cooked then (replayStringLiteral src span).any fun s => s.value == Initial.ascii "use strict"
  else
    let raw := span.bytes src
    raw == Initial.ascii "'use strict'" || raw == Initial.ascii "\"use strict\""

private def strictPrologue (src : Source) (cooked : Bool) : List Node → Option Span
  | .mk span .expressionStatement (.child expr .nil) _ :: rest =>
    if expr.kind != .stringLiteral then none
    else if strictText src cooked expr.span then some span
    else strictPrologue src cooked rest
  | _ => none

private def directiveSpan (src : Source) (cooked : Bool) : Node → Option Span
  | .mk _ .sourceFile (.many stmts _) _
  | .mk _ .moduleBlock (.many stmts _) _
  | .mk _ .block (.many stmts _) _ => strictPrologue src cooked stmts.values
  | _ => none

private def entersStrict (src : Source) (path : List Ancestor) (n : Node) : Bool :=
  match n.kind with
  | .classDeclaration | .classExpression => true
  | .sourceFile | .moduleBlock => (directiveSpan src false n).isSome
  | .block =>
    path.head?.any (fun a => a.role == "body" && a.parent.kind.jumpBoundary) &&
      (directiveSpan src false n).isSome
  | _ => false

private def inheritedStrict (src : Source) : List Ancestor → Bool
  | [] => false
  | a :: rest => entersStrict src rest a.parent || inheritedStrict src rest

def Visit.strict (env : CheckEnv) (v : Visit) : Bool :=
  env.externalModule || entersStrict env.src v.path v.node || inheritedStrict env.src v.path

theorem Visit.strict_external (env : CheckEnv) (v : Visit) (h : env.externalModule = true) :
    v.strict env = true := by simp [strict, h]

private def nonSimple (n : Node) : Bool :=
  (n.atRole "initializer").isSome || (n.atRole "dotDotDotToken").isSome ||
    (n.atRole "name").any fun x => x.kind == .arrayBindingPattern || x.kind == .objectBindingPattern

private def nonSimpleParameter (env : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == .parameter && nonSimple v.node)
  let a ← v.path.head?
  guard (a.role == "parameters" && a.parent.kind.callable)
  let body ← a.parent.atRole "body"
  guard ((directiveSpan env.src true body).isSome)
  return v.node.span

private def directiveStatement (env : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == .expressionStatement)
  let block :: owner :: _ := v.path | none
  guard (owner.role == "body" && owner.parent.kind.callable && block.parent.kind == .block)
  guard ((owner.parent.childrenAt "parameters").any nonSimple)
  guard (directiveSpan env.src true block.parent == some v.node.span)
  return v.node.span

def directiveChecks : List SyntaxCheck :=
  [⟨.directives, ⟨"non_simple_parameter", by decide⟩, rfl, nonSimpleParameter⟩,
   ⟨.directives, ⟨"directive_statement", by decide⟩, rfl, directiveStatement⟩]

private def directiveResult (text : String) : Option (Bool × List Span) := do
  let .ok file := parseFile (Initial.ascii text) .ts | none
  let strict := (file.tree.visits []).any fun v => v.strict file.env
  return (strict, (candidates directiveChecks file.env file.tree).map (·.span))

example : directiveResult "function f(a = 0) { 'use strict'; }" =
    some (true, [⟨11, 16⟩, ⟨20, 33⟩]) := by decide +kernel
example : directiveResult "function f(a = 0) { 'use \\x73trict'; }" =
    some (false, [⟨11, 16⟩, ⟨20, 36⟩]) := by decide +kernel
example : directiveResult "function f(...xs){;'use strict';}" = some (false, []) := by decide +kernel
example : directiveResult "{'use strict';}" = some (false, []) := by decide +kernel
example : directiveResult "'a';\"use strict\";" = some (true, []) := by decide +kernel

end Spec.TypeScript.Full
