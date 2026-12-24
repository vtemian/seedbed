import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.IndexSignatureExamples

private def signature (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 50 .index_signature (.root .tsx) 0

private def parameters (text : String) : Initial.Reply Delimited :=
  Initial.run grammar (Initial.ascii text) 50 .index_parameters (.root .ts) 0

example : (match signature "[key]:T", signature "[Symbol.iterator]():I", signature "[x ? y : z]" with
    | .fail .miss, .fail .miss, .fail .miss => true
    | _, _, _ => false) = true := by decide +kernel

example : (match signature "[k?:K]:V," with
    | .hit n 9 tr =>
      n.kind == .indexSignature && n.children.map Node.kind == [.parameter, .typeReference] &&
      tr.marks.take 2 == [⟨.index_signature, "brackets", 0, 9⟩, ⟨.index_parameters, "brackets", 0, 6⟩] &&
      tr.marks.contains ⟨.parameter, "optional", 2, 3⟩
    | _ => false) = true := by decide +kernel

example : (match parameters "[]", parameters " [x, y, ]" with
    | .hit a 2 _, .hit b 9 tr =>
      a.items.values.isEmpty && a.items.span == ⟨1, 1⟩ && !a.items.trailingComma &&
      b.span == ⟨1, 9⟩ && b.items.span == ⟨2, 7⟩ && b.items.trailingComma &&
      b.items.values.map Node.span == [⟨2, 3⟩, ⟨5, 6⟩] &&
      tr.marks.take 1 == [⟨.index_parameters, "brackets", 0, 9⟩]
    | _, _ => false) = true := by decide +kernel

example : (match signature "[]", signature "[k: ]" with
    | .hit n 2 _, .fail (.syntaxError 4) => n.kind == .indexSignature && n.children.isEmpty
    | _, _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.IndexSignatureExamples
