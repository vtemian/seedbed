import Spec.TypeScript.Full.Grammar
import Spec.TypeScript.Full.Traversal

namespace Spec.TypeScript.Full.ClassElementExamples

open Initial (ascii run)

private def ctx := (Initial.Context.root .tsx).enter (.classBody false)

private def element (text : String) : Initial.Reply Node :=
  run grammar (ascii text) 64 .class_element ctx 0

private def dispatch (text label : String) (kind : Kind) : Bool :=
  match element text with
  | .hit n stop tr => stop == text.length && n.kind == kind &&
    tr.marks.contains ⟨.class_element, label, 0, stop⟩
  | _ => false

example : dispatch "static(){}" "method" .methodDeclaration := by decide +kernel
example : dispatch "get x(){}" "getter" .getAccessor := by decide +kernel
example : dispatch "set x(v){}" "setter" .setAccessor := by decide +kernel
example : dispatch "[k:T]:U;" "index" .indexSignature := by decide +kernel
example : dispatch "[k]!:T;" "property" .propertyDeclaration := by decide +kernel
example : dispatch "constructor();" "constructor" .«constructor» := by decide +kernel
example : dispatch "'constr\\u0075ctor'(){}" "constructor" .«constructor» := by decide +kernel
example : dispatch "'constructor'<T>(){}" "method" .methodDeclaration := by decide +kernel

example : (match element "accessor #x:T;" with
    | .hit n 14 tr => n.kind == .propertyDeclaration && n.span == ⟨0, 14⟩ &&
      n.children.map Node.kind == [.accessorKeyword, .privateIdentifier, .typeReference] &&
      tr.marks.contains ⟨.auto_accessor, "accessor", 8, 14⟩
    | _ => false) = true := by decide +kernel

example : (match element "static {}" with
    | .hit n 9 tr => n.kind == .classStaticBlockDeclaration &&
      n.children.map Node.kind == [.block] && n.preorder.map (·.flags.awaitContext) == [false, true] &&
      tr.marks.contains ⟨.static_block, "block", 0, 9⟩
    | _ => false) = true := by decide +kernel

example : (match element "declare x:T;" with
    | .hit n 12 _ => n.children.map Node.kind == [.declareKeyword, .identifier, .typeReference] &&
      n.preorder.all (·.flags.ambient)
    | _ => false) = true := by decide +kernel

private def body (text : String) : Initial.Reply Delimited :=
  run grammar (ascii text) 64 .class_body ctx 0

example : (match body "{ x y }", body "{ x:T\n() }", body "{ x @d y }" with
    | .fail (.syntaxError 2), .fail (.syntaxError 6), .fail (.syntaxError 4) => true
    | _, _, _ => false) = true := by decide +kernel

example : (match body " { }" with
    | .hit b 4 _ => b.span == ⟨1, 4⟩ && b.items.span == ⟨2, 2⟩ && b.items.values.isEmpty
    | _ => false) = true := by decide +kernel

example : (match body "{ ; x\ny  }" with
    | .hit b 10 tr => b.span == ⟨0, 10⟩ && b.items.span == ⟨1, 7⟩ && !b.items.trailingComma &&
      b.items.values.map Node.kind == [.semicolonClassElement, .propertyDeclaration, .propertyDeclaration] &&
      tr.marks.contains ⟨.automatic_semicolon, "line_break", 5, 5⟩ &&
      tr.marks.contains ⟨.automatic_semicolon, "close_brace", 7, 7⟩
    | _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.ClassElementExamples
