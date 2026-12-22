import Spec.TypeScript.Full.Grammar
import Spec.TypeScript.Full.Traversal

namespace Spec.TypeScript.Full.ArrowExamples

open Initial (ascii run)

theorem bareGeneric_modes :
    (match run grammar (ascii "<T>(x)=>x") 64 .arrow_function (.root .ts) 0,
           run grammar (ascii "<T>(x)=>x") 64 .arrow_function (.root .tsx) 0 with
    | .hit n 9 tr, .fail .miss =>
      n.kind == .arrowFunction && tr.marks.head? == some ⟨.arrow_function, "generic", 0, 9⟩
    | _, _ => false) = true := by decide +kernel

private def parse (text : String) : Initial.Reply Node :=
  run grammar (ascii text) 96 .assignment_expression (.root .tsx) 0

example : (match parse "c?(x):y=>y" with
    | .hit n 10 tr =>
      n.children.map Node.kind == [.identifier, .questionToken, .parenthesizedExpression,
        .colonToken, .arrowFunction] &&
      tr.marks.filter (fun m => m.rule == .arrow_function || m.rule == .return_annotation ||
        m.rule == .parenthesized_head) == [⟨.arrow_function, "simple", 6, 10⟩]
    | _ => false) = true := by decide +kernel

example : (match parse "c?(x):T=>x:y" with
    | .hit n 12 tr =>
      n.children.map Node.kind == [.identifier, .questionToken, .arrowFunction, .colonToken, .identifier] &&
      tr.marks.contains ⟨.arrow_function, "parenthesized", 2, 10⟩ &&
      tr.marks.contains ⟨.return_annotation, "colon", 5, 7⟩
    | _ => false) = true := by decide +kernel

private def fallback (text : String) (kind : Kind) : Bool :=
  match parse text with
  | .hit n stop tr => stop == text.length && n.kind == kind &&
    tr.marks.all (fun m => m.rule != .arrow_function && m.rule != .async_arrow_head &&
      m.rule != .single_parameter && m.rule != .parameter_list && m.rule != .parenthesized_head)
  | _ => false

example : fallback "async(x)" .callExpression := by decide +kernel
example : fallback "(x=1)" .parenthesizedExpression := by decide +kernel

example : (match parse "x=>y=>{return y;}" with
    | .hit n 17 tr => n.preorder.map Node.kind == [.arrowFunction, .parameter, .identifier,
        .equalsGreaterThanToken, .arrowFunction, .parameter, .identifier, .equalsGreaterThanToken,
        .block, .returnStatement, .identifier] &&
      tr.marks.filter (fun m => m.rule == .concise_body) ==
        [⟨.concise_body, "expression", 3, 17⟩, ⟨.concise_body, "block", 6, 17⟩]
    | _ => false) = true := by decide +kernel

example : (match parse "async x=>await x" with
    | .hit n 16 tr => tr.marks.contains ⟨.arrow_function, "async_simple", 0, 16⟩ &&
      n.preorder.map (·.flags.awaitContext) == [false, false, false, false, false, true, true]
    | _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.ArrowExamples
