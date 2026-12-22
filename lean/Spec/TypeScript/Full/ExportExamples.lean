import Spec.TypeScript.Full.Grammar
import Spec.TypeScript.Full.Traversal

namespace Spec.TypeScript.Full.ExportExamples

private def parse (text : String) (ctx : Initial.Context := .root .tsx) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 70 .export_declaration ctx 0

private def typeOnly : Node → Option Bool
  | .mk _ .exportDeclaration (.optionalMany none (.flag b _)) _ => some b
  | _ => none

private def exportFlags (ctx : Initial.Context) (n : Node) : Bool :=
  n.flags == Flags.ofContext ctx &&
    (n.preorder.drop 1).all (fun child => child.flags == Flags.ofContext (ctx.enter .exportBody))

example : (match parse "export {x};" with
    | .hit n 11 tr =>
      typeOnly n == some false && exportFlags (.root .tsx) n &&
      n.preorder.map Node.kind == [.exportDeclaration, .namedExports, .exportSpecifier, .identifier] &&
      tr.marks.take 3 == [⟨.export_declaration, "named", 0, 11⟩, ⟨.export_clause, "named", 6, 10⟩,
        ⟨.named_exports, "braces", 6, 10⟩]
    | _ => false) = true := by decide +kernel

private def generator := (Initial.Context.root .ts).enter (.functionBody .generator)

example : (match parse "export type * as 'ns' from 'm';" generator with
    | .hit n 31 tr =>
      typeOnly n == some true && exportFlags generator n && !n.flags.awaitContext &&
      n.children.all (fun child => child.flags.awaitContext && child.flags.yieldContext) &&
      n.preorder.map Node.kind == [.exportDeclaration, .namespaceExport, .stringLiteral, .stringLiteral] &&
      tr.marks.contains ⟨.export_declaration, "namespace", 0, 31⟩ &&
      tr.marks.contains ⟨.export_clause, "namespace", 11, 21⟩ &&
      tr.marks.contains ⟨.namespace_export, "star", 11, 21⟩ &&
      tr.marks.contains ⟨.module_export_name, "string", 16, 21⟩
    | _ => false) = true := by decide +kernel

example : (match parse "export {x} from 'm' with {k:'v'};" with
    | .hit n 33 tr =>
      exportFlags (.root .tsx) n && n.children.map Node.kind == [.namedExports, .stringLiteral, .importAttributes] &&
      n.children.map Node.span == [⟨7, 10⟩, ⟨16, 19⟩, ⟨20, 32⟩] &&
      tr.marks.contains ⟨.module_attributes, "with", 19, 32⟩
    | _ => false) = true := by decide +kernel

private def detached (text : String) : Bool :=
  match parse text with
  | .hit n 17 tr =>
    typeOnly n == some false && n.children.map Node.kind == [.stringLiteral] &&
    tr.marks.contains ⟨.export_declaration, "star", 0, 17⟩ &&
    tr.marks.contains ⟨.automatic_semicolon, "line_break", 17, 17⟩ &&
    tr.tokens.map Token.kind == [.kwExport, .star, .kwFrom, .stringLiteral]
  | _ => false

example : detached "export * from 'm'\nwith {}" && detached "export * from 'm'\nassert {}" := by
  decide +kernel

example : (match parse "export *;", parse "export * as N;" with
    | .fail (.syntaxError 8), .fail (.syntaxError 13) => true
    | _, _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.ExportExamples
