import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.AccessorSignatureExamples

private def accessor (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 60 .accessor_signature (.root .tsx) 0

example : (match accessor "get():T", accessor "set?:T", accessor "get: T" with
    | .fail .miss, .fail .miss, .fail .miss => true
    | _, _, _ => false) = true := by decide +kernel

example : (match accessor "get\nx():T;" with
    | .hit n 10 tr =>
      n.kind == .getAccessor && n.children.map Node.kind == [.identifier, .typeReference] &&
      tr.marks.take 1 == [⟨.accessor_signature, "getter", 0, 10⟩] &&
      tr.marks.contains ⟨.type_member_terminator, "semicolon", 9, 10⟩
    | _ => false) = true := by decide +kernel

example : (match accessor "set\n[k](v:T)," with
    | .hit n 13 tr =>
      n.kind == .setAccessor && n.children.map Node.kind == [.computedPropertyName, .parameter] &&
      tr.marks.take 1 == [⟨.accessor_signature, "setter", 0, 13⟩] &&
      tr.marks.contains ⟨.type_member_terminator, "comma", 12, 13⟩
    | _ => false) = true := by decide +kernel

example : (match accessor "get x()\n {}", accessor "set x(v)\n{}" with
    | .fail (.syntaxError 9), .fail (.syntaxError 9) => true
    | _, _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.AccessorSignatureExamples
