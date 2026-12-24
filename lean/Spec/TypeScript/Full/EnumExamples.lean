import Spec.TypeScript.Full.Grammar
import Spec.TypeScript.Full.Traversal

namespace Spec.TypeScript.Full.EnumExamples

private def parse (text : String) (ctx : Initial.Context := .root .ts) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 70 .enum_declaration ctx 0

private def members : Node → Option (Span × Bool × List Span)
  | .mk _ .enumDeclaration (.optionalMany _ (.child _ (.many xs .nil))) _ =>
    some (xs.span, xs.trailingComma, xs.values.map Node.span)
  | _ => none

example : (match parse "enum\nE{ /*x*/ };" with
    | .hit n 15 tr => members n == some (⟨7, 7⟩, false, []) &&
      tr.tokens.map Token.kind == [.kwEnum, .identifier, .leftBrace, .rightBrace]
    | _ => false) = true := by decide +kernel

example : (match parse "enum E{ a, 1, if, }" with
    | .hit n 19 tr =>
      members n == some (⟨7, 17⟩, true, [⟨8, 9⟩, ⟨11, 12⟩, ⟨14, 16⟩]) &&
      tr.marks.filter (fun m => m.rule == .enum_member) ==
        [⟨.enum_member, "named", 7, 9⟩, ⟨.enum_member, "named", 10, 12⟩, ⟨.enum_member, "named", 13, 16⟩]
    | _ => false) = true := by decide +kernel

example : (match Initial.run grammar (Initial.ascii "declare const\nenum E{A}") 70 .declaration (.root .tsx) 0 with
    | .hit n 23 tr => n.children.map Node.kind == [.declareKeyword, .constKeyword, .identifier, .enumMember] &&
      n.preorder.all (·.flags.ambient) && tr.marks.contains ⟨.enum_declaration, "enum", 13, 23⟩
    | _ => false) = true := by decide +kernel

private def active := (Initial.Context.root .tsx).enter (.functionBody .asyncGenerator)

example : (match parse "enum E{await=yield}" active with
    | .hit n 19 _ =>
      n.preorder.map Node.kind == [.enumDeclaration, .identifier, .enumMember, .identifier, .identifier] &&
      (n.preorder.take 2).all (fun x => x.flags.awaitContext && x.flags.yieldContext) &&
      (n.preorder.drop 2).all (fun x => !x.flags.awaitContext && !x.flags.yieldContext)
    | _ => false) = true := by decide +kernel

example : (match parse "enum E{x=a in b}" (active.enter .disallowIn) with
    | .hit n 16 tr =>
      (n.preorder.take 4).all (·.flags.disallowIn) &&
      (n.preorder.drop 4).all (fun x => !x.flags.disallowIn) &&
      tr.marks.contains ⟨.initializer, "equal", 8, 15⟩ && tr.marks.contains ⟨.relational, "in", 10, 15⟩
    | _ => false) = true := by decide +kernel

example : (match parse "type E", Initial.run grammar (Initial.ascii ",") 70 .enum_member (.root .ts) 0 with
    | .fail .miss, .fail .miss => true
    | _, _ => false) = true := by decide +kernel

example : (match parse "enum E{#x=22}" with
    | .hit n 13 tr =>
      n.preorder.map Node.kind == [.enumDeclaration, .identifier, .enumMember,
        .privateIdentifier, .numericLiteral] && tr.marks.contains ⟨.property_name, "private", 7, 9⟩
    | _ => false) = true := by decide +kernel

example : (match parse "enum E{,}", parse "enum E{a b}", parse "enum E{a=}" with
    | .fail (.syntaxError 7), .fail (.syntaxError 9), .fail (.syntaxError 9) => true
    | _, _, _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.EnumExamples
