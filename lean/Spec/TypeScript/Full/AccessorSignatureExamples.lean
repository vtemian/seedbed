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
    | .hit g 11 a, .hit s 11 b =>
      g.children.map Node.kind == [.identifier, .block] &&
      s.children.map Node.kind == [.identifier, .parameter, .block] &&
      a.marks.head? == some ⟨.accessor_signature, "getter_body", 0, 11⟩ &&
      b.marks.head? == some ⟨.accessor_signature, "setter_body", 0, 11⟩ &&
      a.marks.contains ⟨.function_body, "block", 7, 11⟩ &&
      b.marks.contains ⟨.function_body, "block", 8, 11⟩
    | _, _ => false) = true := by decide +kernel

example : (match accessor "set x<T>(v:T):T{}" with
    | .hit n 17 tr => n.kind == .setAccessor &&
      n.children.map Node.kind == [.identifier, .typeParameter, .parameter, .typeReference, .block] &&
      tr.marks.all (fun m => m.rule != .type_member_terminator)
    | _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.AccessorSignatureExamples
