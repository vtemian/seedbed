import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.ChainExamples

private def parse (text : String) (decorator : Bool := false) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 48 .left_hand_side ⟨.tsx, { decorator }⟩ 0

private def flagged (text : String) (ends : List Nat) : Bool :=
  match parse text with
  | .hit n q _ => q == text.length &&
      (n.preorder.filter (fun x => x.flags.optionalChain)).map (fun x => x.span.stop) == ends
  | _ => false

example : flagged "a?.b!" [4] := by decide +kernel
example : flagged "a?.b!.x" [7, 5, 4] := by decide +kernel
example : flagged "a?.b!?.x" [8, 4] := by decide +kernel
example : flagged "a?.b!`foo`.#p" [4] := by decide +kernel
example : flagged "(a?.b)!.x" [5] := by decide +kernel
example : flagged "a?.(x)?.`t`" [11, 6] := by decide +kernel
example : flagged "f?.<T>(x)" [9] := by decide +kernel
example : flagged "f?.<T>`x`" [9] := by decide +kernel
example : flagged "a?.b!!<T>(x)" [12, 6, 5, 4] := by decide +kernel
example : flagged "a?.b!!<T>`x`" [4] := by decide +kernel
example : flagged "a?.b!!<T>" [4] := by decide +kernel

example : (match parse "a?.b!.x(y)[i]`t`" with
    | .hit n 16 tr => n.kind == .taggedTemplateExpression && n.flags.optionalChain &&
      tr.marks.filter (fun m => m.rule == .optional_chain || m.rule == .optional_suffix ||
        m.rule == .left_hand_side && m.label == "optional") ==
        [⟨.left_hand_side, "optional", 1, 16⟩, ⟨.optional_chain, "start", 1, 4⟩,
         ⟨.optional_suffix, "property", 3, 4⟩, ⟨.optional_chain, "non_null", 4, 5⟩,
         ⟨.optional_chain, "property", 5, 7⟩, ⟨.optional_chain, "call", 7, 10⟩,
         ⟨.optional_chain, "element", 10, 13⟩, ⟨.optional_chain, "tagged", 13, 16⟩]
    | _ => false) = true := by decide +kernel

example : (match parse "a?.[k][i]" true with
    | .hit n 6 tr => n.flags.decorator && n.flags.optionalChain &&
      n.preorder.map Node.kind == [.elementAccessExpression, .identifier, .questionDotToken, .identifier] &&
      tr.marks.contains ⟨.optional_suffix, "element", 3, 6⟩
    | _ => false) = true := by decide +kernel

private def errorAt (text : String) (pos : Nat) : Bool :=
  match parse text with
  | .fail (.syntaxError p) => p == pos
  | _ => false

example : errorAt "a?. /*x*/ #p[ ]" 3 := by decide +kernel
example : errorAt "a?.b. /*x*/ #p[ ]" 5 := by decide +kernel
example : errorAt "f?.<T> ;" 7 := by decide +kernel
example : errorAt "f?.<T>[x]" 3 := by decide +kernel

end Spec.TypeScript.Full.ChainExamples
