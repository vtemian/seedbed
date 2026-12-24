import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.SignatureExamples

private def signature (text : String) (mode : Mode := .tsx) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 50 .call_signature (.root mode) 0

private def absent (text : String) : Bool :=
  match signature text with
  | .fail .miss => true
  | _ => false

example : ["new:T", "new?():T", "new", "new <<T>>", "n\\u0065w:T"].all absent := by decide +kernel

example : (match signature "new\n<T>(x:T): U," .ts with
    | .hit n 16 tr =>
      n.kind == .constructSignature && n.span == ⟨0, 16⟩ &&
      n.children.map Node.kind == [.typeParameter, .parameter, .typeReference] &&
      tr.marks.take 2 == [⟨.call_signature, "construct", 0, 16⟩, ⟨.type_parameters, "list", 3, 7⟩] &&
      tr.marks.contains ⟨.signature_return, "colon", 12, 15⟩ &&
      tr.marks.contains ⟨.type_member_terminator, "comma", 15, 16⟩
    | _ => false) = true := by decide +kernel

example : (match signature "()", signature "<>(): T" with
    | .hit (.mk _ .callSignature (.optionalMany none _) _) 2 a,
      .hit (.mk _ .callSignature (.optionalMany (some ts) _) _) 7 b =>
      ts.values.isEmpty && ts.span == ⟨1, 1⟩ && a.marks.contains ⟨.call_signature, "call", 0, 2⟩ &&
      b.marks.contains ⟨.signature_return, "colon", 4, 7⟩
    | _, _ => false) = true := by decide +kernel

example : (match signature "()\n()", signature "()\n,()" with
    | .hit a 2 first, .hit b 4 second =>
      a.span == ⟨0, 2⟩ && b.span == ⟨0, 4⟩ &&
      first.marks.contains ⟨.type_member_terminator, "semicolon", 2, 2⟩ &&
      first.marks.contains ⟨.automatic_semicolon, "line_break", 2, 2⟩ &&
      second.marks.contains ⟨.type_member_terminator, "comma", 2, 4⟩
    | _, _ => false) = true := by decide +kernel

example : (match signature "() /* */ ()", signature "()\n=> T", signature "n\\u0065w():T" with
    | .fail (.syntaxError 9), .fail (.syntaxError 3), .fail (.syntaxError 0) => true
    | _, _, _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.SignatureExamples
