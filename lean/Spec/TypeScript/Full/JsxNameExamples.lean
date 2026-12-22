import Spec.TypeScript.Full.Grammar
import Spec.TypeScript.Full.Traversal

namespace Spec.TypeScript.Full.JsxNameExamples

private def probe (r : Rule) (text : String) (mode : Mode := .tsx) :=
  Initial.run grammar (Initial.ascii text) 12 r (.root mode) 0

private def tag (text label : String) (kind : Kind) : Bool :=
  match probe .jsx_tag_name text with
  | .hit n stop tr => stop == text.length && n.kind == kind &&
    tr.marks.head? == some ⟨.jsx_tag_name, label, 0, stop⟩
  | _ => false

example : tag "my-tag" "identifier" .identifier := by decide +kernel
example : tag "#if-x" "identifier" .identifier := by decide +kernel
example : tag "this" "this" .thisKeyword := by decide +kernel
example : tag "this:path" "namespace" .jsxNamespacedName := by decide +kernel
example : tag "my-tag.class" "member" .propertyAccessExpression := by decide +kernel

example : (match probe .jsx_namespaced_name " this : my-tag" with
    | .hit n 14 tr => n.span == ⟨1, 14⟩ &&
      n.children.map (fun x => (x.kind, x.span)) == [(.identifier, ⟨1, 5⟩), (.identifier, ⟨8, 14⟩)] &&
      tr.tokens.map Token.goal == [.jsxTag, .normal, .jsxTag] &&
      tr.marks.head? == some ⟨.jsx_namespaced_name, "colon", 0, 14⟩
    | _ => false) = true := by decide +kernel

example : (match probe .jsx_member_name "UI.Form.Input" with
    | .hit n 13 tr => n.preorder.map Node.kind == [.propertyAccessExpression,
        .propertyAccessExpression, .identifier, .identifier, .identifier] &&
      tr.tokens.map Token.goal == [.jsxTag, .normal, .normal, .normal, .normal] &&
      tr.marks.head? == some ⟨.jsx_member_name, "dot", 0, 13⟩ &&
      tr.marks.filter (fun m => m.rule == .property_access) ==
        [⟨.property_access, "name", 3, 7⟩, ⟨.property_access, "name", 8, 13⟩]
    | _ => false) = true := by decide +kernel

example : (match probe .jsx_tag_name "this.C", probe .jsx_tag_name "A.my-tag" with
    | .hit a 6 _, .hit b 4 _ => a.children.map Node.kind == [.thisKeyword, .identifier] &&
      b.children.map Node.span == [⟨0, 1⟩, ⟨2, 4⟩]
    | _, _ => false) = true := by decide +kernel

example : (match probe .jsx_attribute_name "this", probe .jsx_attribute_name "xml:lang" with
    | .hit a 4 ta, .hit b 8 tb => a.kind == .identifier && b.kind == .jsxNamespacedName &&
      ta.marks.head? == some ⟨.jsx_attribute_name, "identifier", 0, 4⟩ &&
      tb.marks.head? == some ⟨.jsx_attribute_name, "namespace", 0, 8⟩
    | _, _ => false) = true := by decide +kernel

example : (match probe .jsx_tag_name "A" .ts, probe .jsx_tag_name " \\u0041",
    probe .jsx_member_name "A.\\u{42}", probe .jsx_attribute_name "a:\\u0062" with
    | .fail .miss, .fail (.syntaxError 1), .fail (.syntaxError 2), .fail (.syntaxError 2) => true
    | _, _, _, _ => false) = true := by decide +kernel

example : (match probe .jsx_member_name "A.#x" with
    | .fail (.syntaxError 4) => true
    | _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.JsxNameExamples
