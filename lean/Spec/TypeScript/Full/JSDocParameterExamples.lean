import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.JSDocParameterExamples

private def params (text : String) : Initial.Reply Delimited :=
  Initial.run grammar (Initial.ascii text) 50 .jsdoc_parameters (.root .tsx) 0

private def param (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 50 .jsdoc_parameter (.root .ts) 0

example : (match params " (this:T, new:U, V,)" with
    | .hit args 20 tr =>
      args.span == ⟨1, 20⟩ && args.items.span == ⟨2, 19⟩ && args.items.trailingComma &&
      args.items.values.map Node.span == [⟨2, 8⟩, ⟨10, 15⟩, ⟨17, 18⟩] &&
      tr.marks.take 1 == [⟨.jsdoc_parameters, "list", 0, 20⟩] &&
      tr.marks.filter (·.rule == .jsdoc_parameter) ==
        [⟨.jsdoc_parameter, "this", 2, 8⟩, ⟨.jsdoc_parameter, "new", 9, 15⟩,
         ⟨.jsdoc_parameter, "unnamed", 16, 18⟩]
    | _ => false) = true := by decide +kernel

example : (match param "number", param "this:T", param "new:U" with
    | .hit (.mk _ .parameter (.optionalMany none (.optional none (.optional none
        (.optional none (.optional (some ty) (.optional none .nil)))))) _) 6 tr,
      .hit a 6 _, .hit b 5 _ =>
      ty.kind == .numberKeyword && tr.marks.contains ⟨.jsdoc_parameter_type, "type", 0, 6⟩ &&
      a.children.map Node.kind == [.identifier, .typeReference] &&
      b.children.map Node.kind == [.identifier, .typeReference]
    | _, _, _ => false) = true := by decide +kernel

example : (match Initial.run grammar (Initial.ascii " ...T=") 50 .jsdoc_parameter_type (.root .ts) 0 with
    | .hit n 6 tr =>
      n.preorder.map Node.kind == [.jSDocOptionalType, .jSDocVariadicType, .typeReference, .identifier] &&
      tr.marks.filter (·.rule == .jsdoc_parameter_type) ==
        [⟨.jsdoc_parameter_type, "variadic", 0, 5⟩, ⟨.jsdoc_parameter_type, "optional", 5, 6⟩] &&
      tr.marks.contains ⟨.type_or_predicate, "type", 4, 5⟩
    | _ => false) = true := by decide +kernel

example : (match param "this T", params "(x:T)" with
    | .fail (.syntaxError 5), .fail (.syntaxError 2) => true
    | _, _ => false) = true := by decide +kernel

example : (match params "(T\n* , U\n* )" with
    | .hit args 12 tr =>
      args.items.span == ⟨1, 8⟩ && args.items.values.map Node.span == [⟨1, 2⟩, ⟨7, 8⟩] &&
      tr.tokens.map Token.kind == [.leftParen, .identifier, .star, .comma, .identifier, .star, .rightParen] &&
      tr.marks.filter (·.rule == .jsdoc_parameter) ==
        [⟨.jsdoc_parameter, "unnamed", 1, 2⟩, ⟨.jsdoc_parameter, "unnamed", 6, 8⟩]
    | _ => false) = true := by decide +kernel

example : (match params "(T\n* =, ...\n* U)" with
    | .hit args 16 tr =>
      args.items.values.all (fun n => n.endsWithOptionalType == (n.span.start == 1)) &&
      tr.marks.contains ⟨.jsdoc_parameter_type, "optional", 2, 6⟩ &&
      tr.marks.contains ⟨.jsdoc_parameter_type, "variadic", 7, 15⟩
    | _ => false) = true := by decide +kernel

example : (match params "(function(\n* T=\n* , U))" with
    | .hit args stop _ => stop == args.span.stop && args.items.values.length == 1
    | _ => false) = true := by decide +kernel

example : [("(T=\n* , U)", 4), ("(T\n* * , U)", 5), ("(\n* number)", 4), ("(function(T\n* * , U))", 14)].all
    (fun (s, offset) => match params s with
      | .fail (.syntaxError p) => p == offset
      | _ => false) := by decide +kernel

example : (match Initial.run grammar (Initial.ascii "...\n* /*") 64 .jsdoc_parameter_type (.root .ts) 0 with
    | .fail (.lexical ⟨.unterminatedComment, 8⟩) => true
    | _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.JSDocParameterExamples
