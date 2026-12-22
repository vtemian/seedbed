import Spec.TypeScript.Full.Rules.Heritage
import Spec.TypeScript.Full.Rules.Signature
import Spec.TypeScript.Full.Rules.TypeParameter

namespace Spec.TypeScript.Full

open Initial (Enclosed Items opt)

def typeDeclarationHead {r} (keyword : TokenKind) : Body r (Token × Node × Option Delimited) :=
  let check : Body r Token := .validate (fun ctx t =>
    if keyword == .kwType && t.precedingLineBreak then some t.span.start
    else if t.kind == .eof || typeParameterName ctx t then none else some t.span.start) (.peek .normal)
  let name : Body r Node := .map Prod.snd (.seq check (.cut (.ref .identifier_reference)))
  .seq (typeKeyword keyword) (.seq name (opt (.ref .type_parameters)))

def typeAliasBody : Body .type_alias_body Node :=
  let intrinsic : Leaf .type_alias_body :=
    ⟨⟨"intrinsic", by decide⟩, .kwIntrinsic, .intrinsicKeyword, fun _ => .nil⟩
  .choice (typeKeywordLeaf intrinsic true) (.tag ⟨"type", by decide⟩ (.ref .type))

def typeAliasDeclaration : Body .type_alias_declaration Node :=
  let tail : Body .type_alias_declaration (Token × Node × Nat) :=
    .seq (requiredRight .equal) (.seq (.cut (.ref .type_alias_body)) (checkedStop (.ref .terminator)))
  .tag ⟨"alias", by decide⟩ (.mapWithContext (fun ctx ((kw, name, params), _, ty, stop) =>
    Node.inContext ctx ⟨kw.span.start, stop⟩ .typeAliasDeclaration
      (.optionalMany none (.child name (.optionalMany (params.map Delimited.items) (.child ty .nil)))))
    (.seq (typeDeclarationHead .kwType) tail))

def interfaceDeclaration : Body .interface_declaration Node :=
  let members : Body .interface_declaration (Enclosed (Items Node)) :=
    .delimited (requiredRight .leftBrace) (.ref .type_member_list) (requiredRight .rightBrace)
  .tag ⟨"interface", by decide⟩ (.mapWithContext (fun ctx ((kw, name, params), bases, body) =>
    Node.inContext ctx ⟨kw.span.start, body.span.stop⟩ .interfaceDeclaration
      (.optionalMany none (.child name (.optionalMany (params.map Delimited.items)
        (.optionalMany bases (.many body.value .nil))))))
    (.seq (typeDeclarationHead .kwInterface) (.seq heritageClauses members)))

end Spec.TypeScript.Full
