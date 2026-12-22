import Spec.TypeScript.Full.Grammar
import Spec.TypeScript.Full.Traversal

namespace Spec.TypeScript.Full.ImportExamples

private def parse (r : Rule) (text : String) :=
  Initial.run grammar (Initial.ascii text) 70 r (.root .tsx) 0

example : (match parse .import_equals_declaration "import type from = require('m');" with
    | .hit (.mk s .importEqualsDeclaration (.optionalMany none
        (.child name (.flag true (.child refNode .nil)))) _) 32 tr =>
      s == ⟨0, 32⟩ && name.span == ⟨12, 16⟩ &&
      refNode.preorder.map Node.kind == [.externalModuleReference, .stringLiteral] &&
      tr.marks.contains ⟨.import_equals_declaration, "type", 0, 32⟩ &&
      tr.marks.contains ⟨.module_reference, "external", 18, 31⟩ &&
      tr.marks.contains ⟨.external_module_reference, "require", 18, 31⟩
    | _ => false) = true := by decide +kernel

example : (match parse .import_equals_declaration "import A=B.C;" with
    | .hit n 13 tr =>
      n.children.map Node.kind == [.identifier, .qualifiedName] &&
      tr.marks.contains ⟨.import_equals_declaration, "ordinary", 0, 13⟩ &&
      tr.marks.contains ⟨.module_reference, "dot", 10, 12⟩
    | _ => false) = true := by decide +kernel

example : (match parse .import_equals_declaration "import A = B.\n<T/>;" with
    | .hit n 13 tr =>
      n.children.map Node.span == [⟨7, 8⟩, ⟨11, 12⟩] &&
      tr.marks.contains ⟨.module_reference, "type_dot", 12, 13⟩ &&
      tr.marks.contains ⟨.automatic_semicolon, "line_break", 13, 13⟩ &&
      tr.tokens.map Token.kind == [.kwImport, .identifier, .equal, .identifier, .dot]
    | _ => false) = true := by decide +kernel

example : (match parse .module_reference "require.X" with
    | .hit n 9 tr =>
      n.kind == .qualifiedName && n.children.map Node.span == [⟨0, 7⟩, ⟨8, 9⟩] &&
      tr.marks == [⟨.module_reference, "name", 0, 7⟩, ⟨.identifier_reference, "name", 0, 7⟩,
        ⟨.module_reference, "dot", 7, 9⟩, ⟨.identifier_reference, "name", 8, 9⟩]
    | _ => false) = true := by decide +kernel

example : (match parse .module_reference "A.class", parse .module_reference "A.",
    parse .module_reference "requ\\u0069re('m')" with
    | .fail (.syntaxError 2), .fail (.syntaxError 2), .fail (.syntaxError 0) => true
    | _, _, _ => false) = true := by decide +kernel

example : (match parse .import_declaration "import defer 'm';" with
    | .hit n 17 tr =>
      n.children.map Node.kind == [.stringLiteral] &&
      tr.marks.contains ⟨.import_declaration, "deferred_side_effect", 0, 17⟩ &&
      tr.marks.contains ⟨.module_specifier, "string", 12, 16⟩
    | _ => false) = true := by decide +kernel

example : (match parse .import_declaration "import 'm'\nwith {x: 1};" with
    | .hit n 23 tr =>
      n.children.map Node.kind == [.stringLiteral, .importAttributes] &&
      tr.marks.contains ⟨.import_declaration, "side_effect", 0, 23⟩ &&
      tr.marks.contains ⟨.module_attributes, "with", 10, 22⟩
    | _ => false) = true := by decide +kernel

example : (match parse .import_declaration "import X from 'm';" with
    | .hit n 18 tr =>
      n.children.map Node.kind == [.importClause, .stringLiteral] &&
      tr.marks.contains ⟨.import_declaration, "clause", 0, 18⟩ &&
      tr.marks.contains ⟨.import_clause, "ordinary", 6, 8⟩
    | _ => false) = true := by decide +kernel

example : (match parse .import_declaration "import('m')", parse .import_declaration "import.meta",
    parse .import_declaration "import X fr\\u006fm 'm';" with
    | .fail .miss, .fail .miss, .fail (.syntaxError 9) => true
    | _, _, _ => false) = true := by decide +kernel

private def rollback (text : String) : Bool :=
  let src := Initial.ascii text
  match Initial.eval src (Initial.run grammar src 70) (.root .ts) 0
      (Initial.opt (r := .statement) (.ref .declaration)) with
  | .hit none 0 tr => tr == {}
  | _ => false

example : rollback "import('m')" && rollback "import.meta" && rollback "import<T>('m')" := by
  decide +kernel

end Spec.TypeScript.Full.ImportExamples
