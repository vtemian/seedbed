import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.ArrayExamples

private def parse (text : String) (ctx : Initial.Context := .root .ts) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 64 .array_literal ctx 0

private def check (text : String) (stop : Nat) (trailing multiLine : Bool)
    (expected : List (Kind × Span)) : Bool :=
  match (Initial.run grammar (Initial.ascii text) 64 .expression (.root .ts) 0 : Initial.Reply Node) with
  | .hit (.mk s .arrayLiteralExpression (.many xs (.flag lines .nil)) _) q tr =>
    q == text.length && s == ⟨0, q⟩ && xs.span == ⟨1, stop⟩ && lines == multiLine &&
    xs.trailingComma == trailing && xs.values.map (fun n => (n.kind, n.span)) == expected &&
    tr.marks.contains ⟨.array_elements, "list", 1, stop⟩ && tr.marks.contains ⟨.primary_expression, "array", 0, q⟩
  | _ => false

example : check "[\n]" 1 false true [] := by decide +kernel
example : check "[x,\ny]" 5 false false
    [(.identifier, ⟨1, 2⟩), (.identifier, ⟨4, 5⟩)] := by decide +kernel
example : check "[x,,,]" 5 true false [(.identifier, ⟨1, 2⟩),
    (.omittedExpression, ⟨3, 3⟩), (.omittedExpression, ⟨4, 4⟩)] := by decide +kernel
example : check "[,,a,...b,]" 10 true false [(.omittedExpression, ⟨1, 1⟩),
    (.omittedExpression, ⟨2, 2⟩), (.identifier, ⟨3, 4⟩), (.spreadElement, ⟨5, 9⟩)] := by decide +kernel

example : (match parse "[ /*a*/ , , ]" with
    | .hit n 13 tr => n.children.map Node.span == [⟨1, 1⟩, ⟨9, 9⟩] &&
        tr.marks.contains ⟨.array_element, "elision", 1, 9⟩ &&
        tr.marks.contains ⟨.array_element, "elision", 9, 11⟩
    | _ => false) = true := by decide +kernel

private def restricted : Initial.Context := ⟨.tsx, { allowIn := false, decorator := true }⟩

example : (match parse "[a,,...(b in c)]" restricted with
    | .hit n 16 tr => n.preorder.map (fun x => (x.flags.disallowIn, x.flags.decorator)) ==
        List.replicate 5 (true, true) ++ List.replicate 4 (false, false) &&
        tr.marks.contains ⟨.spread_element, "dots", 4, 15⟩
    | _ => false) = true := by decide +kernel

private def errorAt (text : String) (pos : Nat) : Bool :=
  match parse text restricted with
  | .fail (.syntaxError p) => p == pos
  | _ => false

example : errorAt "[a in b]" 2 := by decide +kernel
example : errorAt "[...a in b]" 5 := by decide +kernel
example : errorAt "[...,x]" 4 := by decide +kernel
example : errorAt "[x,=]" 3 := by decide +kernel
example : errorAt "[x," 3 := by decide +kernel

end Spec.TypeScript.Full.ArrayExamples
