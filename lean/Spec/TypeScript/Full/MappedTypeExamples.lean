import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.MappedTypeExamples

private def primary (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 64 .primary_type (.root .tsx) 0

example : (match primary "{ -readonly [K in T as U]+?: V; x:X }" with
    | .hit n 37 tr =>
      n.kind == .mappedType &&
      n.children.map Node.kind == [.minusToken, .typeParameter, .typeReference, .plusToken,
        .typeReference, .propertySignature] &&
      n.children.map Node.span == [⟨2, 3⟩, ⟨13, 19⟩, ⟨23, 24⟩, ⟨25, 26⟩, ⟨29, 30⟩, ⟨32, 35⟩] &&
      tr.marks.take 2 == [⟨.primary_type, "mapped", 0, 37⟩, ⟨.mapped_type, "braces", 0, 37⟩] &&
      tr.marks.contains ⟨.terminator, "explicit", 30, 31⟩ &&
      tr.marks.contains ⟨.type_member_list, "list", 31, 35⟩
    | _ => false) = true := by decide +kernel

example : (match primary "{[k]:T}", primary "{[k:K]:V}", primary "{[K in T]\nx:T}" with
    | .hit a 7 _, .hit b 9 _, .hit c 14 tr =>
      a.children.map Node.kind == [.propertySignature] &&
      b.children.map Node.kind == [.indexSignature] &&
      c.children.map Node.kind == [.typeParameter, .propertySignature] &&
      tr.marks.contains ⟨.automatic_semicolon, "line_break", 9, 9⟩
    | _, _, _ => false) = true := by decide +kernel

example : (match primary "{+readonly [K T]:V}", primary "{[K in T]:U,}" with
    | .fail (.syntaxError 14), .fail (.syntaxError 11) => true
    | _, _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.MappedTypeExamples
