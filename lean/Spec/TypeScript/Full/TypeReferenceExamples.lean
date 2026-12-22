import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.TypeReferenceExamples

private def parse (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 64 .type (.root .tsx) 0

private def qualified (text : String) : Bool :=
  match parse text with
  | .hit n q tr => q == text.length && n.preorder.map Node.kind ==
      [.typeReference, .qualifiedName, .identifier, .identifier] &&
    tr.marks.contains ⟨.type_reference, "entity", 0, q⟩
  | _ => false

example : qualified "number.X" && qualified "n\\u0075mber.\\u0069f" := by decide +kernel
example : (match parse "keyof new", parse "new" with
    | .hit n 9 tr, .fail (.syntaxError 3) =>
      n.preorder.map Node.kind == [.typeOperator, .typeReference, .identifier] &&
      tr.marks.contains ⟨.primary_type, "reference", 5, 9⟩ &&
      tr.tokens.map Token.kind == [.kwKeyof, .kwNew]
    | _, _ => false) = true := by decide +kernel
example : (match parse "number" with
    | .hit n 6 _ => n.kind == .numberKeyword
    | _ => false) = true := by decide +kernel

private def arguments : Node → Option (Span × Nat × Bool)
  | .mk _ .typeReference (.child _ (.optionalMany (some xs) .nil)) _ =>
    some (xs.span, xs.values.length, xs.trailingComma)
  | _ => none

example : (match parse "F<A<B,>>=" with
    | .hit n 8 tr => n.preorder.filterMap arguments == [(⟨2, 7⟩, 1, false), (⟨4, 6⟩, 1, true)] &&
      (tr.tokens.filter (fun t => t.kind == .greater)).map (fun t => (t.goal, t.span)) ==
        [(.typeDelimiter, ⟨6, 7⟩), (.typeDelimiter, ⟨7, 8⟩)] &&
      tr.marks.contains ⟨.type_argument, "type", 2, 7⟩
    | _ => false) = true := by decide +kernel
example : (match parse "A.< >" with
    | .hit n 5 tr => arguments n == some (⟨3, 3⟩, 0, false) &&
      tr.marks.contains ⟨.entity_name, "type_dot", 1, 2⟩
    | _ => false) = true := by decide +kernel
example : (match parse "F\n<T>" with
    | .hit (.mk _ .typeReference (.child _ (.optionalMany none .nil)) _) 1 _ => true
    | _ => false) = true := by decide +kernel
example : (match parse "F.#x", parse "F<if>" with
    | .fail (.syntaxError 4), .fail (.syntaxError 2) => true
    | _, _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.TypeReferenceExamples
