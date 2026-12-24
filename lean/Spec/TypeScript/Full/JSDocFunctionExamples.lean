import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.JSDocFunctionExamples

private def parse (text : String) (mode : Mode := .tsx) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 60 .type (.root mode) 0

example : ["function", "function.X", "function<T>"].all (fun text =>
    match parse text with
    | .hit n 8 tr =>
      n.preorder.map Node.kind == [.typeReference, .identifier] &&
      tr.marks.contains ⟨.primary_type, "jsdoc_function", 0, 8⟩ &&
      tr.marks.contains ⟨.jsdoc_function_type, "reference", 0, 8⟩
    | _ => false) := by decide +kernel

example : (match parse "function()", parse "function(number): void" .ts with
    | .hit (.mk _ .jSDocFunctionType (.many xs (.optional none (.derived .nil))) _) 10 _,
      .hit n 22 tr =>
      xs.values.isEmpty && xs.span == ⟨9, 9⟩ &&
      n.preorder.map Node.kind == [.jSDocFunctionType, .parameter, .numberKeyword, .voidKeyword] &&
      tr.marks.contains ⟨.signature_return, "colon", 16, 22⟩
    | _, _ => false) = true := by decide +kernel

example : (match parse "function\n(T): x is U" with
    | .hit n 20 tr =>
      n.children.map Node.kind == [.parameter, .typePredicate] &&
      tr.marks.contains ⟨.primary_type, "jsdoc_function", 0, 20⟩ &&
      tr.marks.contains ⟨.jsdoc_function_type, "signature", 0, 20⟩ &&
      tr.marks.contains ⟨.jsdoc_parameters, "list", 8, 12⟩ &&
      tr.marks.contains ⟨.type_or_predicate, "predicate", 13, 20⟩
    | _ => false) = true := by decide +kernel

example : (match parse "function(x:T)" with
    | .fail (.syntaxError 10) => true
    | _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.JSDocFunctionExamples
