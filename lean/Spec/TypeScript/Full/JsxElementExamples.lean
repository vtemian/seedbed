import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.JsxElementExamples

private def parse (text : String) (r : Rule) :=
  Initial.run grammar (Initial.ascii text) 96 r (.root .tsx) 0

private def complete (input : String) (kind : Kind) : Bool :=
  match parse input .jsx_element with
  | .hit n stop _ => stop == input.length && n.kind == kind
  | _ => false

example : complete "<A/>" .jsxSelfClosingElement := by decide +kernel
example : complete "<this.C></this . C>" .jsxElement := by decide +kernel
example : complete "<svg:path xml:lang='en'/>" .jsxSelfClosingElement := by decide +kernel
example : complete "<C<A<B>> value={v} />" .jsxSelfClosingElement := by decide +kernel
example : complete "<A p q='' r={}>{}</A>" .jsxElement := by decide +kernel
example : complete "<A p=<B/> {...x,y}>{...xs}</A>" .jsxElement := by decide +kernel
example : complete "<A><A/></A>" .jsxElement := by decide +kernel

example : (match parse "<><A/><B/></>" .jsx_fragment with
    | .hit n 13 _ => n.kind == .jsxFragment && n.children.length == 4
    | _ => false) = true := by decide +kernel

example : (match parse "<A></a>" .jsx_element, parse "<A><B></A>" .jsx_element,
    parse "<UI.A></UI.B>" .jsx_element, parse "<A>" .jsx_element with
    | .fail (.syntaxError 5), .fail (.syntaxError 4), .fail (.syntaxError 8), .fail (.syntaxError 1) => true
    | _, _, _, _ => false) = true := by decide +kernel

example : (match parse "<C<T>/>" .jsx_self_closing_element,
    parse "<C<T>></C>" .jsx_self_closing_element with
    | .hit n 7 tr, .fail .miss => n.kind == .jsxSelfClosingElement &&
      tr.marks.head? == some ⟨.jsx_self_closing_element, "tag", 0, 7⟩
    | _, _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.JsxElementExamples
