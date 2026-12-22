import Spec.TypeScript.Full.Rules.TypeParameter

namespace Spec.TypeScript.Full

open Initial (Items opt tok)

def enumMember : Body .enum_member Node :=
  let key : Body .enum_member Node := .map Prod.snd
    (.seq (.negative (tok .privateIdentifier)) (.ref .property_name))
  .tag ⟨"named", by decide⟩ (.mapWithContext (fun ctx (name, value, stop) =>
    Node.inContext ctx ⟨name.span.start, stop⟩ .enumMember (.child name (.optional value .nil)))
    (.seq key (.seq (opt (.within .allowIn (.ref .initializer))) .here)))

def enumMembers : Body .enum_declaration (Items Node) :=
  .within .type (.commaItems (.ref .enum_member) true true)

def enumDeclaration : Body .enum_declaration Node :=
  let lead : Body .enum_declaration Token := .validate (fun ctx t =>
    if t.kind == .eof || typeParameterName ctx t then none else some t.span.start) (.peek .normal)
  let name : Body .enum_declaration Node := .map Prod.snd (.seq lead (.cut (.ref .identifier_reference)))
  let members : Body .enum_declaration (Initial.Enclosed (Items Node)) :=
    .delimited (requiredRight .leftBrace) enumMembers (requiredRight .rightBrace)
  .tag ⟨"enum", by decide⟩ (.mapWithContext (fun ctx (kw, id, body) =>
    Node.inContext ctx ⟨kw.span.start, body.span.stop⟩ .enumDeclaration
      (.optionalMany none (.child id (.many body.value .nil))))
    (.seq (typeKeyword .kwEnum) (.seq name members)))

end Spec.TypeScript.Full
