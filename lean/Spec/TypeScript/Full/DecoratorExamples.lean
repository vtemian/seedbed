import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.DecoratorExamples

private def single (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 60 .decorator (.root .tsx) 0

private def stacked (text : String) : Initial.Reply (Initial.Items Node) :=
  Initial.run grammar (Initial.ascii text) 60 .decorator_list (.root .tsx) 0

example : (match single "@d[x]" with
    | .hit n 2 tr =>
      n.preorder.map Node.kind == [.decorator, .identifier] &&
      n.preorder.map Node.flags == [{}, { decorator := true }] &&
      tr.tokens.map Token.kind == [.at, .identifier]
    | _ => false) = true := by decide +kernel

example : (match single "@d?.[x]", single "@(d[x])" with
    | .hit chain 7 _, .hit group 7 _ =>
      chain.preorder.map Node.kind == [.decorator, .elementAccessExpression, .identifier,
        .questionDotToken, .identifier] &&
      chain.preorder.map (fun n => n.flags.decorator) == [false, true, true, true, false] &&
      group.preorder.map Node.kind == [.decorator, .parenthesizedExpression, .elementAccessExpression,
        .identifier, .identifier] &&
      group.preorder.map (fun n => n.flags.decorator) == [false, true, false, false, false]
    | _, _ => false) = true := by decide +kernel

example : (match stacked " @a /* */ @b() x" with
    | .hit ds 14 tr =>
      ds.span == ⟨0, 14⟩ && !ds.trailingComma && ds.values.map Node.span == [⟨1, 3⟩, ⟨10, 14⟩] &&
      tr.marks.filter (fun m => m.rule == .decorator || m.rule == .decorator_expression) ==
        [⟨.decorator, "at", 0, 3⟩, ⟨.decorator_expression, "operand", 2, 3⟩,
         ⟨.decorator, "at", 3, 14⟩, ⟨.decorator_expression, "operand", 11, 14⟩]
    | _ => false) = true := by decide +kernel

example : (match stacked "x", stacked "@a @)" with
    | .fail .miss, .fail (.syntaxError 4) => true
    | _, _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.DecoratorExamples
