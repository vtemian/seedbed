import Spec.TypeScript.Full.Grammar
import Spec.TypeScript.Full.Traversal

namespace Spec.TypeScript.Full.NamespaceExamples

private def parse (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 70 .declaration (.root .ts) 0

example : (match parse "namespace A. B.default {}" with
    | .hit n 25 tr =>
      let parts := n.preorder.filter (fun x => x.kind == .moduleDeclaration)
      parts.map Node.span == [⟨0, 25⟩, ⟨13, 25⟩, ⟨15, 25⟩] &&
      parts.all (·.flags.namespaceKeyword) &&
      parts.map (·.flags.nestedNamespace) == [false, true, true] &&
      tr.marks.contains ⟨.namespace_body, "namespace", 0, 25⟩ &&
      tr.marks.filter (fun m => m.rule == .namespace_segment) ==
        [⟨.namespace_segment, "dot", 11, 14⟩, ⟨.namespace_segment, "dot", 14, 22⟩] &&
      tr.marks.contains ⟨.module_block, "braces", 22, 25⟩
    | _ => false) = true := by decide +kernel

example : (match parse "namespace A.#b {}" with
    | .hit n 17 tr =>
      (n.preorder.filter (fun x => x.kind == .identifier)).map Node.span == [⟨10, 11⟩, ⟨12, 14⟩] &&
      tr.marks.contains ⟨.namespace_segment, "dot", 11, 14⟩ &&
      tr.marks.contains ⟨.identifier_or_keyword, "hash", 12, 14⟩
    | _ => false) = true := by decide +kernel

example : (match parse "module M{export const enum E{A=1,}}" with
    | .hit n 35 tr =>
      !n.flags.namespaceKeyword &&
      n.preorder.map Node.kind == [.moduleDeclaration, .identifier, .moduleBlock, .enumDeclaration,
        .exportKeyword, .constKeyword, .identifier, .enumMember, .identifier, .numericLiteral] &&
      tr.marks.contains ⟨.enum_declaration, "enum", 21, 34⟩ &&
      tr.marks.contains ⟨.enum_member, "named", 29, 32⟩
    | _ => false) = true := by decide +kernel

example : (match parse "declare module '*.css'" with
    | .hit n 22 tr =>
      n.preorder.map Node.kind == [.moduleDeclaration, .declareKeyword, .stringLiteral] &&
      n.preorder.all (·.flags.ambient) && !n.flags.globalAugmentation &&
      tr.marks.contains ⟨.module_declaration, "ambient", 7, 22⟩ &&
      tr.marks.contains ⟨.automatic_semicolon, "eof", 22, 22⟩
    | _ => false) = true := by decide +kernel

example : (match parse "declare global\n{}" with
    | .hit n 17 tr =>
      n.flags.globalAugmentation && n.preorder.all (·.flags.ambient) &&
      n.children.map Node.kind == [.declareKeyword, .identifier, .moduleBlock] &&
      tr.marks.contains ⟨.global_augmentation, "global", 7, 17⟩
    | _ => false) = true := by decide +kernel

example : (match parse "enum E{'a',[k],}" with
    | .hit n 16 tr =>
      n.kind == .enumDeclaration &&
      (n.children.flatMap Node.children).map Node.kind == [.stringLiteral, .computedPropertyName] &&
      tr.marks.contains ⟨.enum_declaration, "enum", 0, 16⟩
    | _ => false) = true := by decide +kernel

example : (match parse "namespace 'm' {}", parse "module M;", parse "namespace A. {}" with
    | .fail (.syntaxError 10), .fail (.syntaxError 8), .fail (.syntaxError 13) => true
    | _, _, _ => false) = true := by decide +kernel

private def missed (text : String) : Bool :=
  match parse text with
  | .fail .miss => true
  | _ => false

example : ["module(x)", "namespace.x", "module\n'm'", "namespace\nA {}", "global()",
    "declare\nglobal {}"].all missed = true := by decide +kernel

end Spec.TypeScript.Full.NamespaceExamples
