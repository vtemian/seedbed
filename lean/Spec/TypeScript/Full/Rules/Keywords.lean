import Spec.TypeScript.Full.Body
import Spec.TypeScript.Full.Rules.Names

namespace Spec.TypeScript.Full

open Initial (tok)

def thisExpression : Body .this_expression Node :=
  let leaf : Leaf .this_expression := ⟨⟨"keyword", by decide⟩, .kwThis, .thisKeyword, fun _ => .nil⟩
  leaf.form .normal

def superKeyword : Body .super_keyword Node :=
  let leaf : Leaf .super_keyword := ⟨⟨"token", by decide⟩, .kwSuper, .superKeyword, fun _ => .nil⟩
  leaf.form .normal

def nextKind {r} (kind : TokenKind) : Body r Token :=
  .guard (fun _ t => t.kind == kind) (.peek .normal)

private def superHead (label : Alternative .super_expression) (next : Body .super_expression Token) :
    Body .super_expression Node :=
  .tag label (.map Prod.fst (.seq (.ref .super_keyword) next))

def superExpression : Body .super_expression Node :=
  .choice (superHead ⟨"call", by decide⟩ (nextKind .leftParen))
    (.choice (superHead ⟨"property", by decide⟩ (nextKind .dot))
      (superHead ⟨"element", by decide⟩ (.cut (nextKind .leftBracket))))

private def importBefore (label : Alternative .import_head) (kind : TokenKind) :
    Body .import_head Node :=
  .tag label (.mapWithContext (fun ctx (t, _) => Node.inContext ctx t.span .importKeyword .nil)
    (.seq (tok .kwImport) (nextKind kind)))

def importHead : Body .import_head Node :=
  .choice (importBefore ⟨"arguments", by decide⟩ .leftParen)
    (importBefore ⟨"angle", by decide⟩ .less)

def identifierOrKeyword : Body .identifier_or_keyword Node :=
  .choice (.tag ⟨"name", by decide⟩ (.ref .property_identifier))
    (nameLeaf ⟨"hash", by decide⟩ (tok .privateIdentifier))

def propertyWord (t : Token) : Bool :=
  t.kind == .privateIdentifier || Initial.NameRole.property.accepts t.kind

def requiredProperty {r} (name : Body r Node) : Body r Node :=
  .map Prod.snd (.seq (.validate (fun _ t =>
    if propertyWord t || t.kind == .eof then none else some t.span.start) (.peek .normal)) (.cut name))

private def metaHead (label : Alternative .meta_property) (keyword : TokenKind)
    (h : keyword ∈ [TokenKind.kwNew, .kwImport]) : Body .meta_property Node :=
  .tag label (.mapWithContext
    (fun ctx (first, _, name) => Node.inContext ctx ⟨first.span.start, name.span.stop⟩
      .metaProperty (.token keyword h (.child name .nil)))
    (.seq (tok keyword) (.seq (tok .dot) (requiredProperty (.ref .identifier_or_keyword)))))

def metaProperty : Body .meta_property Node :=
  .choice (metaHead ⟨"new", by decide⟩ .kwNew (by decide))
    (metaHead ⟨"import", by decide⟩ .kwImport (by decide))

end Spec.TypeScript.Full
