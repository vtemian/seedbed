import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.ParameterExamples

private def receiver (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 30 .this_parameter
    ((Initial.Context.root .ts).enter (.parameters .asyncGenerator)) 0

example : (match receiver "thi\\u0073: T" with
    | .hit n 12 tr =>
      n.kind == .parameter && n.span == ⟨0, 12⟩ &&
      n.children.map Node.kind == [.identifier, .typeReference] &&
      n.children.map Node.flags == [n.flags, {}] && n.flags.awaitContext && n.flags.yieldContext &&
      tr.tokens.map Token.kind == [.kwThis, .colon, .identifier] &&
      tr.marks.take 2 == [⟨.this_parameter, "this", 0, 12⟩, ⟨.annotation, "colon", 9, 12⟩]
    | _ => false) = true := by decide +kernel

example : (match receiver "this?: T", receiver "this: )", receiver "this: thi\\u0073" with
    | .hit n 4 _, .fail (.syntaxError 6), .fail (.syntaxError 6) =>
      n.children.map Node.kind == [.identifier]
    | _, _, _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.ParameterExamples
