import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.ImportAttributesExamples

private def options (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 60 .import_type_attributes (.root .tsx) 0

private def attrs (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 60 .import_attributes (.root .ts) 0

example : (match options " , { with: {x:1,}, }" with
    | .hit (.mk s .importAttributes (.token k _ (.many xs (.flag multi .nil))) _) 20 tr =>
      k == .kwWith && s == ⟨11, 17⟩ && !multi && xs.trailingComma &&
      xs.span == ⟨12, 16⟩ && xs.values.map Node.span == [⟨12, 15⟩] &&
      tr.marks.take 3 == [⟨.import_type_attributes, "options", 0, 20⟩,
        ⟨.import_attributes, "with_colon", 4, 17⟩, ⟨.attribute_entry, "name", 12, 15⟩]
    | _ => false) = true := by decide +kernel

example : (match attrs "assert: {\n}" with
    | .hit (.mk s .importAttributes (.token k _ (.many xs (.flag multi .nil))) _) 11 tr =>
      k == .kwAssert && s == ⟨8, 11⟩ && multi && xs.values.isEmpty &&
      xs.span == ⟨9, 9⟩ && !xs.trailingComma &&
      tr.marks == [⟨.import_attributes, "assert_colon", 0, 11⟩]
    | _ => false) = true := by decide +kernel

example : (match attrs "with:{x:1,\ny:2}" with
    | .hit (.mk _ .importAttributes (.token _ _ (.many xs (.flag multi .nil))) _) 15 _ =>
      !multi && !xs.trailingComma && xs.values.map Node.span == [⟨6, 9⟩, ⟨11, 14⟩]
    | _ => false) = true := by decide +kernel

example : (match options ")", attrs "with {}", options " , { with: {}, )" with
    | .fail .miss, .fail (.syntaxError 5), .fail (.syntaxError 15) => true
    | _, _, _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.ImportAttributesExamples
