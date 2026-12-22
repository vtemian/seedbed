import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.CallableTypeExamples

private def parsed (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 50 .type (.root .tsx) 0

example : (match parsed " abstract\nnew <T>(x:T) => T" with
    | .hit n 27 tr =>
      n.kind == .constructorType && n.span == ⟨1, 27⟩ &&
      n.children.map Node.kind == [.abstractKeyword, .typeParameter, .parameter, .typeReference] &&
      tr.marks.take 3 == [⟨.type, "constructor", 0, 27⟩, ⟨.constructor_type, "abstract", 0, 27⟩,
        ⟨.type_parameters, "list", 13, 17⟩] &&
      tr.marks.contains ⟨.parameter_list, "parameters", 17, 22⟩ &&
      tr.marks.contains ⟨.signature_return, "arrow", 22, 27⟩
    | _ => false) = true := by decide +kernel

example : (match parsed "new () => x is T", parsed "\\u0061bstract", parsed "\\u0061bstract new() => T" with
    | .hit n 16 tr, .hit name 13 _, .fail (.syntaxError 0) =>
      n.children.map Node.kind == [.typePredicate] && name.kind == .typeReference &&
      tr.marks.contains ⟨.constructor_type, "new", 0, 16⟩
    | _, _, _ => false) = true := by decide +kernel

example : (match parsed "new /* */ X", parsed "new (x: T) /* */ ;", parsed "new () => ;" with
    | .fail (.syntaxError 10), .fail (.syntaxError 17), .fail (.syntaxError 10) => true
    | _, _, _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.CallableTypeExamples
