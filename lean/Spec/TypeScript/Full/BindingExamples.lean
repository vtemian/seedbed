import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.BindingExamples

private def parse (text : String) (ctx : Initial.Context := .root .ts) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 64 .binding_name ctx 0

example : (match parse "{a,b:c,...r=1,}" with
    | .hit (.mk _ .objectBindingPattern (.many xs .nil) _) 15 tr =>
      xs.span == ⟨1, 14⟩ && xs.trailingComma &&
      (xs.values.flatMap Node.preorder).map (fun n => (n.kind, n.span)) ==
        [(.bindingElement, ⟨1, 2⟩), (.identifier, ⟨1, 2⟩),
         (.bindingElement, ⟨3, 6⟩), (.identifier, ⟨3, 4⟩), (.identifier, ⟨5, 6⟩),
         (.bindingElement, ⟨7, 13⟩), (.dotDotDotToken, ⟨7, 10⟩),
         (.identifier, ⟨10, 11⟩), (.numericLiteral, ⟨12, 13⟩)] &&
      tr.marks.contains ⟨.binding_property, "shorthand", 1, 2⟩ &&
      tr.marks.contains ⟨.binding_property, "renamed", 3, 6⟩
    | _ => false) = true := by decide +kernel

example : (match parse "[a=x in y,,...z,]" ⟨.tsx, { allowIn := false }⟩ with
    | .hit n 17 tr => n.preorder.map Node.kind == [.arrayBindingPattern, .bindingElement,
        .identifier, .binaryExpression, .identifier, .inKeyword, .identifier, .omittedExpression,
        .bindingElement, .dotDotDotToken, .identifier] &&
      n.preorder.map (·.flags.disallowIn) == true :: List.replicate 10 false &&
      tr.marks.contains ⟨.binding_element, "elision", 10, 11⟩
    | _ => false) = true := by decide +kernel

private def active := (Initial.Context.root .ts).enter (.functionBody .asyncGenerator)

example : (match parse "{await,yield,p:[yield,await]}" active with
    | .hit n 29 _ => n.preorder.all (fun x => x.flags.awaitContext && x.flags.yieldContext) &&
      n.children.map Node.kind == [.bindingElement, .bindingElement, .bindingElement]
    | _ => false) = true := by decide +kernel

private def errorAt (text : String) (pos : Nat) : Bool :=
  match parse text with
  | .fail (.syntaxError p) => p == pos
  | _ => false

example : errorAt "[a=]" 3 && errorAt "{a=}" 3 := by decide +kernel
example : errorAt "{a:}" 3 && errorAt "{[x]}" 4 := by decide +kernel
example : errorAt "[...]" 4 && errorAt "{...}" 4 := by decide +kernel
example : errorAt "{a,,b}" 3 && errorAt "{default}" 8 := by decide +kernel

end Spec.TypeScript.Full.BindingExamples
