import Spec.TypeScript.Full.Grammar
import Spec.TypeScript.Full.Traversal

namespace Spec.TypeScript.Full.ExportAssignmentExamples

private def parse (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 70 .declaration (.root .tsx) 0

private def direct (tr : Initial.Derivation) (r : Rule) (label : String) (stop : Nat) : Bool :=
  tr.marks.contains ⟨r, label, 0, stop⟩ &&
    !tr.marks.any (fun m => m.rule == .exported_declaration)

example : (match parse "export default await x;" with
    | .hit (.mk _ .exportAssignment (.optionalMany none (.flag false (.child expr .nil))) flags) 23 tr =>
      !flags.awaitContext && expr.preorder.all (·.flags.awaitContext) &&
      expr.preorder.map Node.kind == [.awaitExpression, .identifier] &&
      direct tr .export_default "expression" 23
    | _ => false) = true := by decide +kernel

example : (match parse "export = x;" with
    | .hit (.mk _ .exportAssignment (.optionalMany none (.flag true (.child expr .nil))) flags) 11 tr =>
      !flags.awaitContext && expr.flags.awaitContext && expr.kind == .identifier &&
      direct tr .export_assignment "equals" 11
    | _ => false) = true := by decide +kernel

example : (match parse "export as namespace Lib;" with
    | .hit n 24 tr =>
      n.kind == .namespaceExportDeclaration && n.children.map Node.kind == [.identifier] &&
      n.preorder.all (fun child => !child.flags.awaitContext) &&
      direct tr .namespace_export_declaration "namespace" 24
    | _ => false) = true := by decide +kernel

example : (match parse "export type {T};" with
    | .hit n 16 tr =>
      n.kind == .exportDeclaration && n.children.map Node.kind == [.namedExports] &&
      direct tr .export_declaration "named" 16
    | _ => false) = true := by decide +kernel

private def modified (text label : String) (kind : Kind) (children : List Kind) : Bool :=
  match parse text with
  | .hit n stop tr =>
    stop == text.length && n.span == ⟨0, stop⟩ && n.kind == kind &&
    n.children.map Node.kind == children &&
    tr.marks.any (fun m => m.rule == .exported_declaration && m.label == label)
  | _ => false

example : modified "export default interface I {}" "default" .interfaceDeclaration
    [.exportKeyword, .defaultKeyword, .identifier] = true := by decide +kernel
example : modified "export import X = A.B;" "named" .importEqualsDeclaration
    [.exportKeyword, .identifier, .qualifiedName] = true := by decide +kernel
example : modified "export type T=number;" "named" .typeAliasDeclaration
    [.exportKeyword, .identifier, .numberKeyword] = true := by decide +kernel

example : (match Initial.run grammar (Initial.ascii "export default interface I {}") 70
    .export_default (.root .ts) 0 with
    | .fail .miss => true
    | _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.ExportAssignmentExamples
