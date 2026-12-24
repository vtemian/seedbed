import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.DeclarationExamples

private def parse (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 60 .declaration (.root .tsx) 0

example : (match parse "type T = intrinsic;" with
    | .hit n 19 tr =>
      n.kind == .typeAliasDeclaration && n.children.map Node.kind == [.identifier, .intrinsicKeyword] &&
      tr.marks.take 2 == [⟨.declaration, "statement", 0, 19⟩, ⟨.type_alias_declaration, "alias", 0, 19⟩] &&
      tr.marks.contains ⟨.type_alias_body, "intrinsic", 8, 18⟩
    | _ => false) = true := by decide +kernel

example : (match parse " export type T = intrinsic.X" with
    | .hit n 28 tr =>
      n.span == ⟨1, 28⟩ && n.children.map Node.kind == [.exportKeyword, .identifier, .typeReference] &&
      tr.marks.contains ⟨.type_alias_body, "type", 16, 28⟩ &&
      tr.marks.contains ⟨.automatic_semicolon, "eof", 28, 28⟩
    | _ => false) = true := by decide +kernel

example : (match parse "declare interface I<T>{}" with
    | .hit n 24 tr =>
      n.kind == .interfaceDeclaration &&
      n.children.map Node.kind == [.declareKeyword, .identifier, .typeParameter] &&
      tr.marks.contains ⟨.interface_declaration, "interface", 7, 24⟩ &&
      tr.marks.contains ⟨.type_member_list, "list", 23, 23⟩
    | _ => false) = true := by decide +kernel

example : (match parse "interface X extends A<T>, B<T>{x:T}" with
    | .hit n 35 tr =>
      let bases := (n.children.flatMap Node.children).filter (fun b => b.kind == .expressionWithTypeArguments)
      n.children.map Node.kind == [.identifier, .heritageClause, .propertySignature] &&
      tr.marks.contains ⟨.heritage_clause, "extends", 11, 30⟩ &&
      tr.marks.filter (fun m => m.rule == .heritage_element) ==
        [⟨.heritage_element, "base", 19, 24⟩, ⟨.heritage_element, "base", 25, 30⟩] &&
      tr.marks.contains ⟨.type_arguments_in_expression, "list", 21, 24⟩ &&
      tr.marks.contains ⟨.type_arguments, "list", 27, 30⟩ &&
      bases.map Node.span == [⟨20, 24⟩, ⟨26, 30⟩] &&
      bases.all (fun b => b.children.map Node.kind == [.identifier, .typeReference])
    | _ => false) = true := by decide +kernel

example : (match parse "type T=;", parse "interface I{" with
    | .fail (.syntaxError 7), .fail (.syntaxError 12) => true
    | _, _ => false) = true := by decide +kernel

private def untouched (text : String) : Bool :=
  let src := Initial.ascii text
  match Initial.eval src (Initial.run grammar src 60) (.root .ts) 1
      (Initial.opt (r := .statement) (.ref .declaration)) with
  | .hit none 1 tr => tr == {}
  | _ => false

example : ["x name", "x declare value", "xtype(x)", "xinterface.x", "xtype\nX = Y",
    "xdeclare interface\nI {}", "xabstract\ntype X = Y"].all untouched = true := by decide +kernel

end Spec.TypeScript.Full.DeclarationExamples
