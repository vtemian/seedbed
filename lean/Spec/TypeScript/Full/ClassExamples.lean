import Spec.TypeScript.Full.Grammar
import Spec.TypeScript.Full.Traversal

namespace Spec.TypeScript.Full.ClassExamples

open Initial (ascii run)

private def expr (text : String) : Initial.Reply Node :=
  run grammar (ascii text) 64 .class_expression (.root .tsx) 0

private def decl (text : String) : Initial.Reply Node :=
  run grammar (ascii text) 64 .declaration (.root .ts) 0

example : (match expr "class {}" with
    | .hit n 8 tr => n.kind == .classExpression && n.children.isEmpty &&
      tr.marks.contains ⟨.class_body, "braces", 5, 8⟩
    | _ => false) = true := by decide +kernel

example : (match expr "class implements {}" with
    | .hit n 19 tr => n.children.map Node.kind == [.identifier] &&
      tr.marks.contains ⟨.binding_identifier, "name", 5, 16⟩
    | _ => false) = true := by decide +kernel

example : (match expr "class implements I {}" with
    | .hit n 21 tr => n.children.map Node.kind == [.heritageClause] &&
      tr.marks.contains ⟨.heritage_clause, "implements", 5, 18⟩
    | _ => false) = true := by decide +kernel

example : (match run grammar (ascii " @d class C{}") 64 .primary_expression (.root .tsx) 0 with
    | .hit n 13 tr => n.kind == .classExpression && n.span == ⟨1, 13⟩ &&
      n.preorder.map Node.kind == [.classExpression, .decorator, .identifier, .identifier] &&
      n.preorder.map (·.flags.decorator) == [false, false, true, false] &&
      tr.marks.contains ⟨.primary_expression, "class", 0, 13⟩
    | _ => false) = true := by decide +kernel

example : (match decl " export class C<T> extends B{x;}" with
    | .hit n 32 tr => n.kind == .classDeclaration && n.span == ⟨1, 32⟩ && !n.flags.awaitContext &&
      n.children.map Node.kind == [.exportKeyword, .identifier, .typeParameter,
        .heritageClause, .propertyDeclaration] &&
      n.children.map (·.flags.awaitContext) == [false, false, false, true, true] &&
      tr.marks.contains ⟨.class_declaration, "class", 7, 32⟩
    | _ => false) = true := by decide +kernel

example : (match decl "export default class {}" with
    | .hit n 23 tr => n.children.map Node.kind == [.exportKeyword, .defaultKeyword] &&
      tr.marks.contains ⟨.exported_declaration, "default", 0, 23⟩
    | _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.ClassExamples
