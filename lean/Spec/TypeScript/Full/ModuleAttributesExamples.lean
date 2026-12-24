import Spec.TypeScript.Full.Grammar
import Spec.TypeScript.Full.Traversal

namespace Spec.TypeScript.Full.ModuleAttributesExamples

private def parse (r : Rule) (text : String) (ctx : Initial.Context := .root .ts) :=
  Initial.run grammar (Initial.ascii text) 70 r ctx 0

example : (match parse .module_specifier "'m'+x" with
    | .hit n 3 tr =>
      n.kind == .stringLiteral && tr.marks == [⟨.module_specifier, "string", 0, 3⟩] &&
      tr.tokens.map Token.kind == [.stringLiteral]
    | _ => false) = true := by decide +kernel

example : (match parse .module_specifier " ns.m" with
    | .hit n 5 tr =>
      n.kind == .propertyAccessExpression && n.span == ⟨1, 5⟩ &&
      tr.marks.head? == some ⟨.module_specifier, "expression", 0, 5⟩
    | _ => false) = true := by decide +kernel

example : (match parse .module_attributes " with {\nx:1,'x':f(), }"
    ((Initial.Context.root .tsx).enter .ambient) with
    | .hit (.mk s .importAttributes (.token k _ (.many xs (.flag multi .nil))) flags) 22 tr =>
      k == .kwWith && s == ⟨1, 22⟩ && multi && flags.ambient && xs.trailingComma &&
      xs.span == ⟨7, 20⟩ && xs.values.map Node.span == [⟨8, 11⟩, ⟨12, 19⟩] &&
      (xs.values.flatMap Node.preorder).all (·.flags.ambient) &&
      (xs.values.flatMap Node.children).map Node.kind ==
        [.identifier, .numericLiteral, .stringLiteral, .callExpression] &&
      tr.marks.filter (fun m => m.rule == .attribute_entry) ==
        [⟨.attribute_entry, "name", 7, 11⟩, ⟨.attribute_entry, "string", 12, 19⟩]
    | _ => false) = true := by decide +kernel

example : (match parse .assert_clause "assert {}", parse .module_attributes "assert {}" with
    | .hit (.mk s .importAttributes (.token k _ (.many xs (.flag multi .nil))) _) 9 tr,
      .hit _ 9 outer =>
      k == .kwAssert && s == ⟨0, 9⟩ && !multi && !xs.trailingComma &&
      xs.span == ⟨8, 8⟩ && xs.values.isEmpty &&
      tr.marks == [⟨.assert_clause, "assert", 0, 9⟩] &&
      outer.marks == ⟨.module_attributes, "assert", 0, 9⟩ :: tr.marks
    | _, _ => false) = true := by decide +kernel

private def attachment (text : String) (isImport expected : Bool) : Bool :=
  let src := Initial.ascii text
  let owner := if isImport then Rule.import_declaration else Rule.export_declaration
  match Initial.eval src (Initial.run grammar src 70) (.root .tsx) 0
      (Initial.opt (attachedAttributes (r := owner) isImport)) with
  | .hit none 0 tr => !expected && tr == {}
  | .hit (some n) stop _ => expected && n.kind == .importAttributes && stop == text.length
  | _ => false

example : attachment "\nwith {}" true true && attachment "\nwith {}" false false := by decide +kernel
example : attachment "\nassert {}" true false && attachment "\nassert {}" false false := by decide +kernel
example : attachment " assert {}" true true && attachment " with {}" false true := by decide +kernel

example : (match parse .assert_clause "assert: {}", parse .module_attributes "with {x 1}",
    parse .module_attributes "with {x:}", parse .module_attributes "with {x:1," with
    | .fail (.syntaxError 6), .fail (.syntaxError 8), .fail (.syntaxError 8), .fail (.syntaxError 10) => true
    | _, _, _, _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.ModuleAttributesExamples
