import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.TypeMemberExamples

private def members (text : String) : Initial.Reply (Initial.Items Node) :=
  Initial.run grammar (Initial.ascii text) 60 .type_member_list (.root .tsx) 0

example : (match members "get x():T\nset x(v)\nnew():C," with
    | .hit xs 27 tr =>
      xs.span == ⟨0, 27⟩ && !xs.trailingComma &&
      xs.values.map Node.kind == [.getAccessor, .setAccessor, .constructSignature] &&
      tr.marks.take 1 == [⟨.type_member_list, "list", 0, 27⟩] &&
      tr.marks.filter (fun m => m.rule == .type_member) ==
        [⟨.type_member, "accessor", 0, 9⟩, ⟨.type_member, "accessor", 9, 18⟩,
         ⟨.type_member, "signature", 18, 27⟩] &&
      tr.marks.contains ⟨.automatic_semicolon, "line_break", 9, 9⟩
    | _ => false) = true := by decide +kernel

example : (match members " readonly [k:K]:V," with
    | .hit ⟨_, [.mk span .indexSignature (.optionalMany (some mods) _) _], false⟩ 18 tr =>
      span == ⟨1, 18⟩ && mods.span == ⟨0, 9⟩ && mods.values.map Node.kind == [.readonlyKeyword] &&
      tr.marks.filter (fun m => m.rule == .type_member) ==
        [⟨.type_member, "modifiers", 0, 9⟩, ⟨.type_member, "index", 9, 18⟩]
    | _ => false) = true := by decide +kernel

example : (match members "[Symbol.iterator]():I; #p:T", members "x=y" with
    | .hit a 27 first, .hit b 0 second =>
      a.values.map Node.kind == [.methodSignature, .propertySignature] &&
      first.marks.contains ⟨.type_member, "named", 0, 22⟩ &&
      first.marks.contains ⟨.property_name, "private", 22, 25⟩ &&
      b.values.isEmpty && second.tokens.isEmpty && second.marks == [⟨.type_member_list, "list", 0, 0⟩]
    | _, _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.TypeMemberExamples
