import Spec.TypeScript.Full.Grammar
import Spec.TypeScript.Full.Traversal

namespace Spec.TypeScript.Full.MethodExamples

open Initial (ascii run)

private def method (text : String) : Initial.Reply Node :=
  run grammar (ascii text) 80 .method_declaration (.root .ts) 0

private def getter (text : String) : Initial.Reply Node :=
  run grammar (ascii text) 64 .get_accessor (.root .tsx) 0

private def setter (text : String) : Initial.Reply Node :=
  run grammar (ascii text) 64 .set_accessor (.root .tsx) 0

private def named (text label : String) (children : List Kind) : Bool :=
  match method text with
  | .hit n p tr => p == text.length && n.kind == .methodDeclaration &&
      n.children.map Node.kind == children &&
      tr.marks.head? == some ⟨.method_declaration, label, 0, p⟩
  | _ => false

example : named "get(){}" "ordinary" [.identifier, .block] := by decide +kernel
example : named "set(){}" "ordinary" [.identifier, .block] := by decide +kernel
example : named "*g(){}" "generator" [.asteriskToken, .identifier, .block] := by decide +kernel
example : named "async m(){}" "async" [.asyncKeyword, .identifier, .block] := by decide +kernel

example : (match method "m!(){}", run grammar (ascii "m!(){}") 64 .method_declaration
    ((Initial.Context.root .ts).enter (.classMember {})) 0 with
    | .hit n 6 _, .fail .miss => n.children.map Node.kind == [.identifier, .exclamationToken, .block]
    | _, _ => false) = true := by decide +kernel

example : (match run grammar (ascii "*m(){}") 64 .method_declaration
    ((Initial.Context.root .ts).enter (.classMember { isAsync := true })) 0 with
    | .hit n 6 tr => tr.marks.head? == some ⟨.method_declaration, "async_generator", 0, 6⟩ &&
      n.children.map Node.kind == [.asteriskToken, .identifier, .block]
    | _ => false) = true := by decide +kernel

example : (match getter "get(){}", setter "set(){}" with
    | .fail .miss, .fail .miss => true
    | _, _ => false) = true := by decide +kernel

example : (match getter "get x(){}", setter "set x(v){}" with
    | .hit g 9 a, .hit s 10 b =>
      g.kind == .getAccessor && g.children.map Node.kind == [.identifier, .block] &&
      s.kind == .setAccessor && s.children.map Node.kind == [.identifier, .parameter, .block] &&
      a.marks.head? == some ⟨.get_accessor, "getter", 0, 9⟩ &&
      b.marks.head? == some ⟨.set_accessor, "setter", 0, 10⟩
    | _, _ => false) = true := by decide +kernel

example : (match getter "static get x(){}", setter "public set x(v){}" with
    | .hit g 16 _, .hit s 17 _ =>
      g.children.map Node.kind == [.staticKeyword, .identifier, .block] &&
      s.children.map Node.kind == [.publicKeyword, .identifier, .parameter, .block]
    | _, _ => false) = true := by decide +kernel

example : (match method "async *[k](){yield await x;}" with
    | .hit n 28 tr =>
      n.preorder.map Node.kind == [.methodDeclaration, .asyncKeyword, .asteriskToken,
        .computedPropertyName, .identifier, .block, .expressionStatement, .yieldExpression,
        .awaitExpression, .identifier] &&
      (n.preorder.take 5).all (fun x => !x.flags.awaitContext && !x.flags.yieldContext) &&
      (n.preorder.drop 5).all (fun x => x.flags.awaitContext && x.flags.yieldContext) &&
      tr.marks.head? == some ⟨.method_declaration, "async_generator", 0, 28⟩ &&
      tr.marks.contains ⟨.function_body, "block", 12, 28⟩
    | _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.MethodExamples
