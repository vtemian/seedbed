import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.TypeParameterExamples

open Initial (ascii run)

private def parameters (text : String) : Initial.Reply Delimited :=
  run grammar (ascii text) 40 .type_parameters (.root .ts) 0

example : (match parameters "<T extends A<B>=C, U,>=T" with
    | .hit args 22 tr =>
      args.span == ⟨0, 22⟩ && args.items.span == ⟨1, 21⟩ && args.items.trailingComma &&
      args.items.values.map Node.span == [⟨1, 17⟩, ⟨19, 20⟩] &&
      (args.items.values.flatMap Node.children).map Node.kind ==
        [.identifier, .typeReference, .typeReference, .identifier] &&
      tr.marks.filter (fun m => m.rule == .type_parameter) ==
        [⟨.type_parameter, "plain", 1, 2⟩, ⟨.type_parameter, "constrained", 2, 15⟩,
         ⟨.type_parameter, "default", 15, 17⟩, ⟨.type_parameter, "plain", 18, 20⟩]
    | _ => false) = true := by decide +kernel

example : (match parameters "<T extends +1 = X>" with
    | .hit args 18 tr =>
      (args.items.values.flatMap Node.children).map Node.kind ==
        [.identifier, .typeReference, .prefixUnaryExpression] &&
      tr.marks.filter (fun m => m.rule == .type_parameter) ==
        [⟨.type_parameter, "plain", 1, 2⟩, ⟨.type_parameter, "expression", 2, 13⟩,
         ⟨.type_parameter, "default", 13, 17⟩]
    | _ => false) = true := by decide +kernel

example : (match parameters "< in out T,static static>" with
    | .hit args 25 tr =>
      args.items.values.map Node.span == [⟨2, 10⟩, ⟨11, 24⟩] &&
      (args.items.values.flatMap Node.children).map Node.kind ==
        [.inKeyword, .outKeyword, .identifier, .staticKeyword, .identifier] &&
      tr.marks.filter (fun m => m.rule == .modifier_list) ==
        [⟨.modifier_list, "keywords", 1, 8⟩, ⟨.modifier_list, "keywords", 11, 17⟩]
    | _ => false) = true := by decide +kernel

example : (match parameters "<>", parameters "<,>", parameters "<T, U" with
    | .hit args 2 _, .fail (.syntaxError 1), .fail (.syntaxError 5) =>
      args.items.values.isEmpty && !args.items.trailingComma
    | _, _, _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.TypeParameterExamples
