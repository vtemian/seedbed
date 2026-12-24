import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.NamedSignatureExamples

private def named (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 60 .named_signature (.root .tsx) 0

example : (match named "[Symbol.iterator]():I;", named "[key]?:T," with
    | .hit a 22 first, .hit b 9 second =>
      a.kind == .methodSignature && a.children.map Node.kind == [.computedPropertyName, .typeReference] &&
      first.marks.filter (fun m => m.rule == .named_signature) ==
        [⟨.named_signature, "name", 0, 17⟩, ⟨.named_signature, "method", 17, 22⟩] &&
      b.kind == .propertySignature && second.marks.filter (fun m => m.rule == .named_signature) ==
        [⟨.named_signature, "name", 0, 5⟩, ⟨.named_signature, "optional", 5, 6⟩,
         ⟨.named_signature, "property", 6, 9⟩]
    | _, _ => false) = true := by decide +kernel

example : (match named "new?():T", named "x\n()" with
    | .hit a 8 first, .hit b 4 second =>
      a.kind == .methodSignature && first.marks.contains ⟨.named_signature, "optional", 3, 4⟩ &&
      b.kind == .methodSignature && second.marks.contains ⟨.named_signature, "method", 1, 4⟩
    | _, _ => false) = true := by decide +kernel

example : (match named "x?:T = v" with
    | .hit n 8 tr =>
      n.children.map Node.kind == [.identifier, .questionToken, .typeReference, .identifier] &&
      tr.marks.contains ⟨.initializer, "equal", 4, 8⟩
    | _ => false) = true := by decide +kernel

example : (match named "x:T y", named "m(x) => T" with
    | .fail (.syntaxError 4), .fail (.syntaxError 5) => true
    | _, _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.NamedSignatureExamples
