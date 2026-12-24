import Spec.TypeScript.Full.Grammar
import Spec.TypeScript.Full.ModuleIndicator
import Spec.TypeScript.Full.Traversal

namespace Spec.TypeScript.Full.FunctionExamples

open Initial (ascii run)

private def declared (text : String) (exported : Option Bool := none) (isAsync : Bool := false) :
    Initial.Reply Node :=
  let ctx := (Initial.Context.root .ts).enter (.declarationHead exported isAsync)
  run grammar (ascii text) 64 .function_declaration ctx 0

private def expr (text : String) : Initial.Reply Node :=
  run grammar (ascii text) 64 .function_expression (.root .tsx) 0

example : (match declared "function f()\nx", declared "function f()\n{}" with
    | .hit sig 12 first, .hit impl 15 last =>
      sig.children.map Node.kind == [.identifier] &&
      first.marks.contains ⟨.automatic_semicolon, "line_break", 12, 12⟩ &&
      impl.children.map Node.kind == [.identifier, .block] &&
      last.marks.contains ⟨.function_body, "block", 12, 15⟩
    | _, _ => false) = true := by decide +kernel

example : (match declared "function(){}" (some true), declared "function(){}" (some false) with
    | .hit n 12 _, .fail (.syntaxError 8) => n.children.map Node.kind == [.block]
    | _, _ => false) = true := by decide +kernel

private def functionNames (label : String) (generator isAsync : Bool) : Bool :=
  let text := if generator then "function*f(){}" else "function f(){}"
  let source := if isAsync then "async " ++ text else text
  match declared text none isAsync, expr source with
  | .hit d p first, .hit e q last =>
    let names := fun (n : Node) => n.children.filter (fun x => x.kind == .identifier)
    d.kind == .functionDeclaration && e.kind == .functionExpression &&
      p == text.length && q == source.length &&
      first.marks.head? == some ⟨.function_declaration, label, 0, p⟩ &&
      last.marks.head? == some ⟨.function_expression, label, 0, q⟩ &&
      (names d).map Node.flags == [Flags.ofContext (.root .ts)] &&
      (names e).map (fun n => (n.flags.yieldContext, n.flags.awaitContext)) == [(generator, isAsync)]
  | _, _ => false

example : functionNames "ordinary" false false := by decide +kernel
example : functionNames "generator" true false := by decide +kernel
example : functionNames "async" false true := by decide +kernel
example : functionNames "async_generator" true true := by decide +kernel

example : (match expr "async function(x=1){}" with
    | .hit n 21 tr =>
      n.preorder.map Node.kind == [.functionExpression, .asyncKeyword, .parameter, .identifier,
        .numericLiteral, .block] &&
      n.preorder.map (·.flags.awaitContext) == [false, false, true, true, true, true] &&
      tr.marks.contains ⟨.initializer, "equal", 16, 18⟩
    | _ => false) = true := by decide +kernel

private def dispatch (text : String) : Initial.Reply Node :=
  run grammar (ascii text) 64 .declaration (.root .ts) 0

example : (match dispatch "export default async function*(){}" with
    | .hit n 34 tr =>
      n.kind == .functionDeclaration && n.span == ⟨0, 34⟩ && n.explicitModule &&
      n.children.map Node.kind == [.exportKeyword, .defaultKeyword, .asyncKeyword,
        .asteriskToken, .block] &&
      tr.marks.contains ⟨.exported_declaration, "default", 0, 34⟩ &&
      tr.marks.contains ⟨.function_declaration, "async_generator", 20, 34⟩
    | _ => false) = true := by decide +kernel

example : (match dispatch "declare function f():T;" with
    | .hit n 23 tr =>
      n.kind == .functionDeclaration && !n.explicitModule && n.preorder.all (·.flags.ambient) &&
      n.children.map Node.kind == [.declareKeyword, .identifier, .typeReference] &&
      tr.marks.contains ⟨.terminator, "explicit", 22, 23⟩
    | _ => false) = true := by decide +kernel

example : (match dispatch "async\nfunction f(){}" with
    | .fail .miss => true
    | _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.FunctionExamples
