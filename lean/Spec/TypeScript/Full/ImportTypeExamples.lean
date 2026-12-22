import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.ImportTypeExamples

private def parse (text : String) (mode : Mode := .tsx) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 64 .type (.root mode) 0

example : (match parse "typeof import('m').A.B<T,>" .ts with
    | .hit (.mk s .importType (.child arg (.optional none (.optional (some name)
        (.optionalMany (some xs) (.flag query .nil))))) _) 26 tr =>
      query && s == ⟨0, 26⟩ && arg.kind == .literalType && name.kind == .qualifiedName &&
      xs.span == ⟨23, 25⟩ && xs.trailingComma && xs.values.map Node.kind == [.typeReference] &&
      tr.marks.filter (fun m => m.rule == .import_type || m.rule == .import_type_body) ==
        [⟨.import_type, "typeof", 0, 26⟩, ⟨.import_type_body, "parentheses", 6, 18⟩,
         ⟨.import_type_body, "qualifier", 18, 22⟩, ⟨.import_type_body, "arguments", 22, 26⟩]
    | _ => false) = true := by decide +kernel

example : (match parse "import('m')<>", parse "import('m').F\n<T>" with
    | .hit (.mk _ .importType (.child _ (.optional none (.optional none
        (.optionalMany (some xs) (.flag query .nil))))) _) 13 tr,
      .hit (.mk _ .importType (.child _ (.optional none (.optional (some n)
        (.optionalMany none _)))) _) 13 _ =>
      !query && xs.values.isEmpty && xs.span == ⟨12, 12⟩ && n.span == ⟨12, 13⟩ &&
      tr.marks.contains ⟨.import_type, "plain", 0, 13⟩
    | _, _ => false) = true := by decide +kernel

example : (match parse "import('m',{with:{}}).X" with
    | .hit n 23 tr =>
      n.children.map Node.kind == [.literalType, .importAttributes, .identifier] &&
      n.children.map Node.span == [⟨7, 10⟩, ⟨17, 19⟩, ⟨22, 23⟩] &&
      tr.marks.contains ⟨.import_type_attributes, "options", 10, 20⟩
    | _ => false) = true := by decide +kernel

example : (match parse "import('m').F<T" with
    | .fail (.syntaxError 15) => true
    | _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.ImportTypeExamples
