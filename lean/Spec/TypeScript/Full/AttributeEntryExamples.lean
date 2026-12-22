import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.AttributeEntryExamples

private def entry (text : String) (mode : Mode := .tsx) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 60 .attribute_entry (.root mode) 0

example : (match entry " type: 'json'," .ts with
    | .hit n 13 tr =>
      n.kind == .importAttribute && n.span == ⟨1, 13⟩ &&
      n.children.map Node.kind == [.identifier, .stringLiteral] &&
      n.children.map Node.span == [⟨1, 5⟩, ⟨7, 13⟩] &&
      tr.marks.take 2 == [⟨.attribute_entry, "name", 0, 13⟩, ⟨.identifier_or_keyword, "name", 0, 5⟩]
    | _ => false) = true := by decide +kernel

example : (match entry "'k':x=y,", entry "if:0", entry "#p:0" with
    | .hit a 7 first, .hit b 4 _, .hit c 4 last =>
      a.children.map Node.kind == [.stringLiteral, .binaryExpression] &&
      first.marks.take 1 == [⟨.attribute_entry, "string", 0, 7⟩] &&
      b.children.map Node.kind == [.identifier, .numericLiteral] &&
      c.children.map Node.kind == [.identifier, .numericLiteral] &&
      last.marks.contains ⟨.identifier_or_keyword, "hash", 0, 2⟩
    | _, _, _ => false) = true := by decide +kernel

example : (match entry "k /* */ 0", entry "'k':}", entry "}" with
    | .fail (.syntaxError 8), .fail (.syntaxError 4), .fail .miss => true
    | _, _, _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.AttributeEntryExamples
